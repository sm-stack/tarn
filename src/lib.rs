//! The optimizer: a kernel graph in, EVM bytecode out, and a check of the
//! bytes against the graph. None of it is trusted; see `formal/` for what is.

pub mod arrays;
pub mod bounds;
pub mod codegen;
pub mod copies;
pub mod effort;
pub mod field;
pub mod graph;
pub mod hint;
pub mod interpret;
pub mod lift;
pub mod lower;
pub mod pack;
pub mod period;
pub mod simplify;
pub mod store;
pub mod site;
pub mod words;
pub mod yul;
pub mod verify_ir;
