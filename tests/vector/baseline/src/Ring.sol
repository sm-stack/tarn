// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// The contract of ../../formal/Main.lean. The getters are functions, since
/// those that solc makes of a public array revert with no data past its end.
contract Ring {
    struct Observation {
        uint32 blockTimestamp;
        int56 tickCumulative;
        uint160 secondsPerLiquidityCumulativeX128;
        bool initialized;
    }

    struct Checkpoint {
        uint64 since;
        uint192 votes;
        uint256 total;
    }

    uint16 index;
    uint16 cardinality;
    Observation[65535] ring;
    uint256[8] weight;
    address[5] guardian;
    Checkpoint[4] checkpoint;
    uint128 last;

    event Observed(uint16 indexed index, uint32 blockTimestamp);

    function observe(uint32 time, int56 tick, uint160 secondsPerLiquidity) external returns (uint16 next) {
        next = uint16((uint256(index) + 1) % cardinality);
        ring[next] = Observation(time, tick, secondsPerLiquidity, true);
        index = next;
        emit Observed(next, time);
    }

    function grow(uint16 size) external {
        uint16 old = cardinality;
        if (old < size) {
            for (uint16 i = old; i < size; i++) ring[i].blockTimestamp = 1;
            cardinality = size;
        }
    }

    function observations(uint256 i) external view returns (uint32, int56, uint160, bool) {
        Observation storage o = ring[i];
        return (o.blockTimestamp, o.tickCumulative, o.secondsPerLiquidityCumulativeX128, o.initialized);
    }

    function weights(uint256 i) external view returns (uint256) {
        return weight[i];
    }

    function shift(uint256 source, uint256 target, uint256 amount) external {
        weight[source] -= amount;
        weight[target] += amount;
    }

    function fill(uint256[] calldata values) external returns (uint256 total) {
        for (uint256 i = 0; i < values.length; i++) {
            uint256 value = values[i];
            total += value;
            weight[i] = value;
        }
    }

    function guardians(uint256 i) external view returns (address) {
        return guardian[i];
    }

    function appoint(uint256 i, address who) external {
        guardian[i] = who;
    }

    function vote(uint256 i, uint192 votes) external {
        Checkpoint storage c = checkpoint[i];
        uint256 old = c.votes;
        c.votes = votes;
        c.total += votes + old;
    }

    function checkpoints(uint256 i) external view returns (uint64, uint192, uint256) {
        Checkpoint storage c = checkpoint[i];
        return (c.since, c.votes, c.total);
    }

    function mark(uint128 x) external {
        weight[0] = x;
        checkpoint[3].since = 1;
        last = x;
    }
}
