use super::ops::OSAKA_BYTE;
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Options {
    /// Project candidates keep oversized frame sets relocatable.
    pub project: bool,
    pub objects: bool,
    /// Link a project's candidate over the EIP-170 limit as one runtime. For
    /// `tarn build --allow-oversize`: nothing that is deployed is laid out so.
    pub allow_oversize: bool,
    /// The region that the frame enters (`structured/region.rs`).
    pub region: Option<super::Callee>,
    /// Compare loop-weighted execution and deployment cost in structured code.
    pub hot: bool,
    /// Wider operand search in the additional profiled layout.
    pub deep_hot: bool,
    /// Hoist overlapping hash prefixes and share straight switch tails.
    pub cascade: bool,
    pub table_only: bool,
    pub frame_order: usize,
    /// Materialize pooled constants with PUSH in loop bodies.
    pub literal_turns: bool,
    /// Reserve repeated literals below a packed frame before placing spills.
    pub page_pool: bool,
    /// Fold certified literal offsets into the address instruction.
    pub immediate_offsets: bool,
    /// Fold a checked literal index into a fixed region base.
    pub static_entries: bool,
    /// Schedule across reads and split cheap values on long turns.
    pub read_schedule: bool,
    /// Include the one-time entry shuffle when comparing loop shapes.
    pub entry_cost: bool,
    /// Keep dominating spills across local edges.
    pub keep_spills: bool,
    /// Source body numbers selected for a bounded last-read search.
    pub hot_bodies: [usize; 3],
    /// Ranked source function IDs for relocatable object scheduling.
    pub hot_frames: [Option<usize>; 16],
    /// Try keeping a repeated wide literal on the stack within a segment.
    pub pin: bool,
    /// Keep repeated wide literals across the frame, independently of
    /// splitting cheap live ranges within a pressure schedule.
    pub pin_wide: bool,
    /// Reuse the next count as a descending index in straight turns.
    pub fuse_count: bool,
    /// Price alternative backedge orders locally on leaf loops.
    pub align_turns: bool,
    /// Make room for a complete operand list when DUP16 is insufficient.
    pub deep_operands: bool,
    /// Use deterministic cleanup and permutation at wide structured joins.
    pub bounded_joins: bool,
    /// Output word zero counts the payload words to return, excluding itself.
    /// An out-of-capacity count returns no data. Structured kernels only.
    pub counted_return: bool,
    /// Bytes between the end of the code and the words that `CodeArg`
    /// reads: the runtime a constructor installs.
    pub image: usize,
    /// Literal past the runtime, absent in creation code and marked facets.
    pub zero_offset: Option<u32>,
    /// Checked head plus a dynamically sized calldata slice.
    pub dynamic_return: bool,
    /// Stream two slices with a checked ABI length word between them.
    pub pair_return: bool,
    /// Return this many bytes of the output words, not all of them.
    pub raw_return: Option<u32>,
    pub beam: usize,
    /// Longest operand arrangement tried before one operation.
    pub max_moves: usize,
    pub max_swap: usize,
    /// How many operations ahead a copy of p may be placed.
    pub lookahead: usize,
    /// Moves explored beyond the shortest arrangement found.
    pub slack: usize,
    /// How many calls the contract is expected to get, as solc's
    /// `optimizer_runs`: what a byte of code is worth against a unit of gas.
    pub runs: u64,
    /// Gas to deploy one byte of code, by which layouts are compared. How a
    /// constant is pushed is not up to it (`push_const`).
    pub byte_gas: u64,
    /// Deployment price before comparing ordered schedules at the lower fork price.
    pub deployment_byte_gas: Option<u64>,
    /// `opt = "size"`: fewer bytes come before less gas (`Objective::size`),
    /// and an exit leaves dead words on the stack.
    pub small: bool,
    /// How often each method is called against the others, by its selector.
    pub weights: &'static [(u32, u32)],
    /// What a way that returns may cost more for fewer bytes.
    pub max_regress: u32,
    /// The bytes that an ordered frame may have with its `image`, or 0 for no
    /// limit. One with more shares code until it has no more (`Structured::fit`).
    pub fit: usize,
    /// A split router only needs a fitting answer on a retry for size.
    pub router: bool,
    /// First successful layout only, for tentative routers and fast builds.
    pub fast: bool,
    /// What the code may have, for a search that ends early where a few layouts
    /// for size are far over that. 0 for one that does not.
    pub scout: usize,
    /// Suppress the Lean code declaration for a discarded Tx runtime.
    pub witness_limit: usize,
    /// Supplied by the ordered exporter for a closed view. Both ceilings
    /// are checked on the flat witness before relocation.
    pub remote_frame: Option<usize>,
    pub remote_copy: usize,
    /// Over that limit copies that were laid out in different ways may get one
    /// body too (`unify.rs`). A build whose checker does not follow such a body
    /// starts again without.
    pub unify: bool,
    /// Leave three zeros after each REVERT, for the mark of a facet
    /// (`marked.rs`).
    pub marked: bool,
    /// The frame was over that limit before a build that starts again.
    pub over: bool,
    /// Computed values a straight-line kernel keeps in memory: 0 for as few
    /// as make a build, none where it builds without.
    pub spill: usize,
    /// Whether a build is made once more with swaps to any depth, and the
    /// cheaper of the two kept (`wider`).
    pub wide: bool,
    /// The work of a search up to which the build is made once more with
    /// `strict`, and kept where it is cheaper (`stricter`): 0 for never.
    pub again: u64,
    /// Whether the operands of an operation are sought a second time with
    /// no copy of a value read for the last time, and both sets of
    /// arrangements go to the beam: the search stops a few moves past the
    /// first arrangement it finds, a DUP of such a value is one move, and
    /// the arrangement that swaps it up and leaves no dead copy is often
    /// never seen. Not the search as given: with it some kernels are
    /// dearer, the beam being as wide as it was for twice the layouts.
    pub strict: bool,
    /// The work past which a search gives up: see `WORK`.
    pub limit: u64,
    /// Whether a function may write its results where a hash takes them
    /// (`Fed`), and not leave them on the stack.
    pub land: bool,
    /// Which side of a branch falls into the place its sides meet, and so
    /// pays no jump: the costlier, or with this the cheaper. The tool does
    /// not know which way a call goes more often.
    pub fall_cheap: bool,
    /// How many turns a loop whose count is an input is expected to take,
    /// where forms of a kernel that take its loops several turns at a time
    /// are compared (`Structured::gas_at`). One, where nothing says: the
    /// measure of every other choice.
    pub turns: u64,
    /// For a straight-line kernel with a repeated part: how many of its
    /// repetitions one turn of the loop build takes.
    pub period: usize,
    /// Set by the layout of a kernel with more than one loop: the search
    /// for the state a loop starts from may go as deep as a call's.
    pub deep_entry: bool,
    /// Set where no copy of a kernel was laid out: a stretch with no
    /// branch that fails in the order as written is tried with each
    /// operation where the first that reads it needs it (`needed_order`).
    pub by_need: bool,
    /// The attempt after one where the stack had no arrangement or did not
    /// reach the layout of a join: dead words are dropped before a stretch that
    /// would leave them below the reach of a SWAP, and a word that lies too
    /// deep has the place of one that is read later.
    pub sweep: bool,
    /// The arms of a dispatch that `sweep` is for, a bit for each. The others
    /// keep the layout that they have without it.
    pub sweep_arms: u128,
    /// Set where `sweep` was not enough for a frame with a loop that keeps more
    /// words than a SWAP reaches (`turns::crowded`). A stretch that no DUP and
    /// SWAP lays out goes through memory (`by_memory`), and that one alone. The
    /// loop loads a word of the call at each read (`turns::reload`), and the words
    /// that its turns carry lie on top at its head (`Emitter::steady_below`).
    pub mends: bool,
    /// How long the stack may be before an operation where the scheduler
    /// sends values to memory as it lays the code out (`evict`): 0 where it
    /// sends none. Set by the layout of a kernel the stack cannot hold.
    pub places: usize,
    /// Force branch lowering for word choices in loop bodies.
    pub turn_jumps: bool,
    /// Where in memory the first of those values goes.
    pub kept_from: usize,
    /// Such a value may have a place that a buffer leaves no room for. The
    /// layout then says where the buffer has to start (`Structured::under`).
    pub under: bool,
    /// How deep a swap goes where values are sent to memory: 16, the
    /// deepest there is, unless a measurement asks for less.
    pub reach: usize,
    /// Whether each loop's state is tried in other orders than the
    /// source's, and its operations at other places (`Shape`): off, one
    /// layout of each loop is made, which bounds the time of a build.
    pub shapes: bool,
    /// Where in memory the first array of a kernel that keeps arrays
    /// lies: past the code's own memory, which `emit_structured` finds by
    /// laying the kernel out once before. 0 where it keeps none.
    pub array_base: usize,
    /// Dedicated word above hash scratch for a single packed read.
    pub rom_scratch: usize,
    /// Place packed literal arrays in a single CREATE2 data contract.
    pub external_rom: bool,
    /// Try the reduced array layout against the unmodified schedule.
    pub reduce: bool,
    /// Competing layout using demand-driven DAG scheduling.
    pub pressure: bool,
    /// How each arm of an ordered frame's dispatch is scheduled, by its
    /// depth (`forms`): 0 as the dispatch is, and any arm past `ARMS`.
    pub arm_forms: [u8; ARMS],
    /// Whether the operands of an EQ or ADD of an ordered frame may come in
    /// either order. As first given they come as the source has them.
    pub either: bool,
    /// Leave out a SWAP1 before an instruction that gives the same word
    /// without it, of the schedule as it was found.
    pub trim: bool,
    /// Keep no wide constant on the stack of an ordered frame: every call pays
    /// for one, whichever method reads it.
    pub bare: bool,
    /// Try the value of a write to storage before the hash that is its slot
    /// (`stores`).
    pub ahead: bool,
    /// A dead word costs nothing while the search ranks stacks. No frame that
    /// ends has to drop one.
    pub idle: bool,
    /// Push such a constant below the forks of the dispatch, where it is read
    /// (`structured::sink`).
    pub sink: bool,
    /// Split cheap live ranges in the pressure layout.
    pub remat: bool,
    /// Charge repeated reloads when choosing the release-first trial's victim.
    pub price_spills: bool,
    /// The stretch restores its surviving stack at an ordered loop latch.
    pub back_edge: bool,
}

impl Default for Options {
    fn default() -> Self {
        Options {
            deep_hot: false,
            hot_frames: [None; 16],
            project: false,
            objects: false,
            allow_oversize: false,
            region: None,
            static_entries: false,
            read_schedule: false,
            entry_cost: false,
            keep_spills: false,
            immediate_offsets: false,
            hot_bodies: [usize::MAX; 3],
            cascade: false,
            table_only: false,
            frame_order: 0,
            fuse_count: false,
            align_turns: false,
            deep_operands: false,
            bounded_joins: false,
            pin: false,
            pin_wide: true,
            literal_turns: false,
            page_pool: false,
            hot: false,
            counted_return: false,
            image: 0,
            zero_offset: None,
            dynamic_return: false,
            pair_return: false,
            raw_return: None,
            beam: 24,
            max_moves: 5,
            max_swap: 6,
            lookahead: 3,
            slack: 1,
            runs: 500,
            byte_gas: OSAKA_BYTE,
            deployment_byte_gas: None,
            small: false,
            weights: &[],
            max_regress: 0,
            fit: 0,
            router: false,
            fast: false,
            scout: 0,
            witness_limit: usize::MAX,
            remote_frame: None,
            remote_copy: 0,
            unify: true,
            marked: false,
            over: false,
            spill: 0,
            wide: true,
            again: 20_000_000,
            strict: false,
            limit: u64::MAX,
            land: true,
            fall_cheap: false,
            turns: 1,
            period: 1,
            deep_entry: false,
            by_need: false,
            sweep: false,
            sweep_arms: 0,
            mends: false,
            places: 0,
            turn_jumps: false,
            kept_from: 0,
            under: false,
            reach: 16,
            shapes: true,
            array_base: 0,
            rom_scratch: 0,
            external_rom: false,
            reduce: false,
            pressure: false,
            arm_forms: [0; ARMS],
            either: false,
            trim: false,
            bare: false,
            ahead: false,
            idle: false,
            sink: false,
            remat: false,
            price_spills: false,
            back_edge: false,
        }
    }
}

thread_local! {
    /// What the search has done since it was last set to zero: the stack
    /// layouts it has looked at while arranging operands. A limit on this
    /// stands for a limit on time, and gives the same build on any machine.
    pub(super) static WORK: Cell<u64> = const { Cell::new(0) };
    // Additional search work shared by all selected turns of a layout.
    pub(super) static HOT_LEFT: Cell<u64> = const { Cell::new(0) };
}

thread_local! {
    /// Whether a stretch failed that the order by need might lay out,
    /// since this was last read: what `Options::by_need` would try.
    pub(super) static UNTRIED: Cell<bool> = const { Cell::new(false) };
}

/// Notes that a stretch failed which another order of its operations
/// might lay out.
pub(super) fn untried() {
    UNTRIED.with(|untried| untried.set(true));
}

/// Whether some stretch failed, since this was last asked, that
/// `Options::by_need` would try in another order. Where none did, building
/// again by need gives the same failure.
pub fn order_untried() -> bool {
    UNTRIED.with(|untried| untried.replace(false))
}

/// Swaps as deep as the EVM has.
const WIDE_SWAP: usize = 16;
/// The wider search may do this many times the work the search as given
/// did, and is not tried where that work was more than `WIDE_UP_TO`.
const WIDE_TIMES: u64 = 8;
const WIDE_UP_TO: u64 = 16_000_000;

/// The search that moves a last read may do this many times the work the
/// search as given did. It does two to three times as much, so it is not
/// tried where that work was more than `Options::again`.
const STRICT_TIMES: u64 = 4;

pub(super) const HOT_WORK: u64 = 24_000_000;

/// What `build` gives, and the work the search did for it.
pub fn worked<T>(build: impl FnOnce() -> T) -> (T, u64) {
    WORK.with(|work| work.set(0));
    HOT_LEFT.with(|left| left.set(HOT_WORK));
    let built = build();
    (built, WORK.with(|work| work.get()))
}

/// The search with swaps to any depth, to follow one as given that did
/// `spent` work: its options, with a limit on its own work; or why it is
/// not tried, which is nothing to tell where a depth was asked for. Deeper
/// swaps find layouts the default misses and lose others the beam then
/// crowds out, so neither depth is better everywhere, and the caller keeps
/// the better build.
pub fn deeper(opt: &Options, spent: u64) -> Result<Options, Option<&'static str>> {
    if !opt.wide || opt.max_swap >= WIDE_SWAP {
        return Err(None);
    }
    if spent > WIDE_UP_TO {
        return Err(Some(
            "swaps to any depth not tried: the search as given was past the limit for trying",
        ));
    }
    Ok(Options {
        max_swap: WIDE_SWAP,
        wide: false,
        limit: WIDE_TIMES * spent.max(100_000),
        ..*opt
    })
}

/// The search that moves a last read (`Options::strict`), to follow one
/// as given that did `spent` work: its options, with a limit on its own
/// work; or why it is not tried. Like `deeper`, a second build for the
/// caller to keep where it is the better one.
pub fn stricter(opt: &Options, spent: u64) -> Result<Options, Option<&'static str>> {
    if opt.again == 0 || opt.strict {
        return Err(None);
    }
    if spent > opt.again {
        return Err(Some(
            "no copy of a last read not tried: the search as given was past the limit for trying",
        ));
    }
    Ok(Options {
        strict: true,
        wide: false,
        again: 0,
        limit: STRICT_TIMES * spent.max(100_000),
        ..*opt
    })
}

/// The schedules an arm of an ordered frame's dispatch may have: as given,
/// without `pressure`, that with no copy of a last read or with swaps to any
/// depth, and with `pressure`, cheap words made again or not. From `LOOPING`
/// on they are for a frame with a loop: as given with swaps to any depth and
/// few moves before an operation, or one more in a wider search. An arm there
/// may also first drop what is dead on top, which `DROPS` more says, and
/// `EITHER` more is `Options::either` with `Options::ahead`. `IDLE` more is
/// `Options::idle`.
pub const DROPS: u8 = 8;
pub const EITHER: u8 = 16;
pub const IDLE: u8 = 32;
pub const FORMS: usize = DROPS as usize;
pub const LOOPING: u8 = 6;
/// The last of them, whose search is by far the longest.
pub const WIDEST: u8 = 7;
/// How many arms can have a form of their own. A build says so where a frame
/// has more.
pub const ARMS: usize = 128;

/// The options of a form, less `DROPS`.
pub fn form(opt: &Options, form: u8) -> Options {
    let (either, ahead, idle) = (opt.either || form & EITHER != 0, opt.ahead || form & EITHER != 0, opt.idle || form & IDLE != 0);
    Options { either, ahead, idle, ..forms(opt)[usize::from(form % DROPS)] }
}

/// The options of a stretch that goes through memory (`Options::mends`).
pub(super) fn by_memory(opt: &Options) -> Options {
    Options { places: 16, deep_operands: true, bounded_joins: true, ..*opt }
}

/// Each form of an arm, and after them each with `EITHER`, with `IDLE` and with
/// both.
pub(super) fn arm_options(opt: &Options) -> [Options; 4 * FORMS] {
    std::array::from_fn(|k| form(opt, (k % FORMS) as u8 + EITHER * (k / FORMS) as u8))
}

fn forms(opt: &Options) -> [Options; FORMS] {
    let plain = Options { pressure: false, remat: false, pin_wide: true, ..*opt };
    [
        *opt,
        plain,
        Options { strict: true, ..plain },
        Options { max_swap: WIDE_SWAP, ..plain },
        Options { pressure: true, remat: true, pin_wide: false, ..*opt },
        Options { pressure: true, remat: false, pin_wide: true, ..*opt },
        Options { max_moves: 3, max_swap: WIDE_SWAP, ..*opt },
        Options { max_moves: 4, max_swap: WIDE_SWAP, slack: opt.slack + 1, beam: 2 * opt.beam, ..*opt },
    ]
}

/// The builds to try after one as given that did `spent` work, each with
/// what it is called: its options, or why it is not tried.
pub fn others(
    opt: &Options,
    spent: u64,
) -> [(&'static str, Result<Options, Option<&'static str>>); 2] {
    [
        ("swaps to any depth", deeper(opt, spent)),
        ("no copy of a last read", stricter(opt, spent)),
    ]
}

/// `build` as given and then each of `others`: one of those where `better`
/// says so of it against what is kept till then; else that, as where the
/// other fails or runs past its limit. `note` is told what became of each.
pub fn wider<T>(
    opt: &Options,
    build: impl Fn(&Options) -> Result<T, String>,
    better: impl Fn(&T, &T) -> bool,
    note: impl Fn(&str),
) -> Result<T, String> {
    let (mut kept, spent) = worked(|| build(opt));
    for (what, other) in others(opt, spent) {
        let other = match other {
            Ok(other) => other,
            Err(why) => {
                why.into_iter().for_each(&note);
                continue;
            }
        };
        kept = match (kept, worked(|| build(&other)).0) {
            (Ok(a), Ok(b)) if better(&b, &a) => {
                note(&format!("{what}: cheaper, kept"));
                Ok(b)
            }
            (Ok(a), Ok(_)) => {
                note(&format!("{what}: not cheaper"));
                Ok(a)
            }
            (Ok(a), Err(why)) => {
                note(&format!("{what}: {why}"));
                Ok(a)
            }
            (Err(_), Ok(b)) => {
                note(&format!("{what}: the only build"));
                Ok(b)
            }
            (Err(why), Err(_)) => Err(why),
        };
    }
    kept
}

/// The work done since it was last set to zero (`WORK`).
pub(crate) fn work_done() -> u64 {
    WORK.with(|work| work.get())
}
