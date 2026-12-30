//! Decide which account may own a region before packing it. A method
//! needing the caller's account (even for SLOAD) must retain that account.
//! A frame with a verified word or array ABI can be called on its own.
//! Data is copied, never entered. Each backend still checks its own ABI.
use super::CODE_LIMIT;
use tarn::graph::{FNode, Parsed};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Transfer {
    Local,
    StaticCall,
    DelegateCall,
    ExtCodeCopy,
}

#[derive(Clone, Copy)]
pub(super) enum Region {
    Table,
    Frame { closed: bool },
    Method { movable: bool },
}

impl Region {
    pub fn transfer(self) -> Transfer {
        match self {
            Self::Table => Transfer::ExtCodeCopy,
            Self::Frame { closed: true } => Transfer::StaticCall,
            Self::Method { movable: true } => Transfer::DelegateCall,
            _ => Transfer::Local,
        }
    }
}

/// The same byte budget for each account, including its mandatory prefix
/// or suffix. A user-supplied test limit may only reduce the protocol cap.
pub(super) fn room(limit: usize, transfer: Transfer) -> usize {
    let reserved = match transfer {
        Transfer::DelegateCall => super::facets::STUB,
        Transfer::ExtCodeCopy => 1, // STOP before the literal bytes
        Transfer::StaticCall | Transfer::Local => 0,
    };
    limit.min(CODE_LIMIT).saturating_sub(reserved)
}

/// A caller-relative pointer and a reverting continuation cannot be passed
/// by the satellite ABI. A frame using the ordered effect chain is never a
/// pure satellite, including an effect nested under a loop.
pub(super) fn frames(graph: &Parsed, source: &[usize]) -> Option<Vec<Transfer>> {
    let mut closed = std::collections::BTreeSet::new();
    let mut routes = Vec::with_capacity(source.len());
    for &id in source {
        let body = graph.bodies.get(id)?;
        let g = &body.graph;
        let independent = body.requires.is_empty()
            && body.ran.is_empty()
            && g.loops
                .iter()
                .all(|lp| closed.contains(&(lp.body as usize)))
            && !g.nodes.iter().any(|op| matches!(op, FNode::Effect(..)));
        // A direct reader can receive a proved calldata window. A nested
        // reader would see the parent's packed arguments in its place.
        if independent
            && !g.nodes.iter().any(|op| {
                matches!(
                    op,
                    FNode::Word(..)
                        | FNode::Input(..)
                        | FNode::Read(..)
                        | FNode::Size
                        | FNode::Value
                        | FNode::Pre(_, _, tarn::graph::CallInput::Calldata, ..)
                        | FNode::HashData(..)
                        | FNode::ACopy(..)
                )
            })
        {
            closed.insert(id);
        }
        routes.push(
            Region::Frame {
                closed: independent,
            }
            .transfer(),
        );
    }
    Some(routes)
}

pub(super) fn has_tables(graph: &Parsed) -> bool {
    std::iter::once(&graph.graph)
        .chain(graph.bodies.iter().map(|b| &b.graph))
        .any(|g| {
            g.nodes
                .iter()
                .any(|op| matches!(op, FNode::ALit(_) | FNode::Rom(..)))
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_inner_revert_keeps_all_enclosing_frames_local() {
        let mut graph = tarn::graph::parse("B\nU 0\nN 0\nB\nxcall 0 w 0 |\nN 0\nU 0\nO 0\n");
        assert_eq!(frames(&graph, &[0, 1]).unwrap(), [Transfer::StaticCall; 2]);
        graph.bodies[0].requires.push((0, vec![], vec![]));
        assert_eq!(frames(&graph, &[0, 1]).unwrap(), [Transfer::Local; 2]);
    }

    #[test]
    fn tables_are_visible_before_array_lowering() {
        assert!(has_tables(&tarn::graph::parse(
            "alit 1 2\nU 0\naget 0 1\nO 2\n"
        )));
        assert!(!has_tables(&tarn::graph::parse("U 0\nO 0\n")));
    }

    #[test]
    fn transfers_keep_the_context_and_reserve_runtime_bytes() {
        assert_eq!(Region::Frame { closed: false }.transfer(), Transfer::Local);
        assert_eq!(
            Region::Method { movable: false }.transfer(),
            Transfer::Local
        );
        assert_eq!(
            Region::Frame { closed: true }.transfer(),
            Transfer::StaticCall
        );
        assert_eq!(
            Region::Method { movable: true }.transfer(),
            Transfer::DelegateCall
        );
        assert_eq!(Region::Table.transfer(), Transfer::ExtCodeCopy);
        assert_eq!(room(usize::MAX, Transfer::StaticCall), CODE_LIMIT);
        assert_eq!(room(usize::MAX, Transfer::ExtCodeCopy), CODE_LIMIT - 1);
        assert_eq!(room(5, Transfer::DelegateCall), 0);
        assert_eq!(room(300, Transfer::DelegateCall), 288);
    }
}
