// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// The same vault for solc, which places the fields and masks them itself.
contract Reference {
    address owner;
    bool paused;
    uint16 fee;
    uint64 nonce;
    uint256 total;
    uint128 low;
    uint128 high;

    address public immutable admin;
    uint256 public immutable cap;

    event FeeSet(address indexed by, uint256 fee);

    constructor(address admin_, address owner_, uint256 cap_, bool paused_) {
        admin = admin_;
        owner = owner_;
        cap = cap_;
        paused = paused_;
    }

    modifier onlyAdmin() {
        require(msg.sender == admin);
        _;
    }

    function fields() external view returns (address, bool, uint16, uint64, uint256, uint128, uint128) {
        return (owner, paused, fee, nonce, total, low, high);
    }

    function setOwner(address who) external onlyAdmin returns (bool) {
        owner = who;
        return true;
    }

    function setPaused(bool on) external onlyAdmin returns (bool) {
        paused = on;
        return true;
    }

    function setFee(uint256 fee_) external onlyAdmin returns (bool) {
        require(fee_ <= type(uint16).max);
        fee = uint16(fee_);
        emit FeeSet(msg.sender, fee_);
        return true;
    }

    function deposit(uint256 a, uint256 b) external returns (uint256) {
        require(!paused);
        uint256 next = uint256(nonce) + 1;
        require(next <= type(uint64).max);
        nonce = uint64(next);
        require(a <= type(uint128).max);
        low = uint128(a);
        require(b <= type(uint128).max);
        high = uint128(b);
        uint256 sum = total + a + b;
        require(sum <= cap);
        total = sum;
        return sum;
    }
}
