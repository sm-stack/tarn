# Sets of frames

Projects that leave their frames open, for the test
`another_set_of_frames_wins_with_a_proof_or_is_lost_alone` of
`src/regression.rs`. A build that has a proof of the frames it was asked for
also tries those that are worth their calls.

- `twice`: a helper called twice at 100,000 runs. Without its frame each case
  costs less, and that layout has a proof as well: it is taken.
- `pick`: a helper called in both ways of a test, with no list at all. As a frame
  of its own it has fewer bytes but costs the one case more, so no proof of it is
  asked.
- `walk`: a helper under a loop. The other set is cheaper, but the generator
  refuses the proof of a turn with its checks. A default build loses the set
  alone and proves the first one again. A strict build ends there and leaves no
  bytes, since the generator should have that proof.
