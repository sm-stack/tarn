// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

/// Independent integer specification for the benchmark.
contract Reference {
    uint256 private constant PRECISION = 100;

    // Match the aligned, disjoint head/tail convention of abiUintArray.
    // solc already checks bounds, but permits unaligned or overlapping tails.
    function checkLayout(uint256[] calldata xp, uint256 head) private pure {
        uint256 start;
        assembly ("memory-safe") {
            start := xp.offset
        }
        require(start >= 36 + head && start % 32 == 4 && xp.length <= 8);
    }

    function index(int128 value, uint256 n) private pure returns (uint256) {
        require(value >= 0);
        // Sign checked above, width unchanged.
        // forge-lint: disable-next-line(unsafe-typecast)
        uint256 i = uint128(value);
        require(i < n);
        return i;
    }

    function get_y(int128 i, int128 j, uint256 x, uint256[] calldata xp, uint256 amp, uint256 d, uint256 n)
        external
        pure
        returns (uint256)
    {
        checkLayout(xp, 224);
        require(i != j && n <= xp.length);
        return solve(xp, amp, d, n, index(j, n), index(i, n), x);
    }

    function get_y_D(uint256 amp, int128 i, uint256[] calldata xp, uint256 d, uint256 n)
        external
        pure
        returns (uint256)
    {
        checkLayout(xp, 160);
        require(n <= xp.length);
        return solve(xp, amp, d, n, index(i, n), n, 0);
    }

    function solve(uint256[] calldata xp, uint256 amp, uint256 d, uint256 n, uint256 target, uint256 source, uint256 x)
        private
        pure
        returns (uint256)
    {
        uint256 ann = amp * n;
        uint256 sum;
        uint256 c = d;
        for (uint256 i; i < n; ++i) {
            if (i == target) continue;
            uint256 xi = i == source ? x : xp[i];
            sum += xi;
            uint256 numerator = c * d;
            c = numerator / (xi * n);
        }
        uint256 scaled = c * d * PRECISION;
        c = scaled / (ann * n);
        uint256 b = sum + d * PRECISION / ann;
        uint256 y = d;
        for (uint256 k; k < 255; ++k) {
            uint256 last = y;
            uint256 numerator = y * y + c;
            y = numerator / (2 * y + b - d);
            if (converged(last, y)) return y;
        }
        revert();
    }

    function converged(uint256 a, uint256 b) private pure returns (bool) {
        return (a >= b ? a - b : b - a) <= 1;
    }

    function get_D(uint256[] calldata xp, uint256 amp, uint256 n) external pure returns (uint256) {
        checkLayout(xp, 96);
        require(n == xp.length);
        uint256 s;
        for (uint256 i; i < n; ++i) {
            s += xp[i];
        }
        if (s == 0) return 0;
        uint256 ann = amp * n;
        uint256 scale = n ** n;
        uint256 d = s;
        for (uint256 k; k < 255; ++k) {
            uint256 p = d;
            for (uint256 i; i < n; ++i) {
                p = p * d / xp[i];
            }
            p /= scale;
            uint256 last = d;
            uint256 numerator = (ann * s / PRECISION + p * n) * d;
            d = numerator / ((ann - PRECISION) * d / PRECISION + (n + 1) * p);
            if (converged(last, d)) return d;
        }
        revert();
    }

    // Remco Bloemen, https://xn--2-umb.com/22/exp-ln (MIT).
    // Q96 arguments, Q192 numerator and Q96 denominator.
    function exp(int256 x) external pure returns (uint256) {
        if (x <= -41446531673892822313) return 0;
        require(x < 135305999368893231589);
        unchecked {
            int256 unit = 1 << 96;
            int256 logTwo = 54916777467707473351141471128;
            int256 u = x * unit / 1e18;
            int256 exponent = (u * unit / logTwo + unit / 2) >> 96;
            int256 z = u - exponent * logTwo;

            int256 t = ((z * (z + 1346386616545796478920950773328)) >> 96) + 57155421227552351082224309758442;
            int256 p = ((t * (t + z - 94201549194550492254356042504812)) >> 96) + 28719021644029726153956944680412240;
            p = p * z + unit * 4385272521454847904659076985693276;

            int256 q = z - 2855989394907223263936484059900;
            q = ((z * q) >> 96) + 50020603652535783019961831881945;
            q = ((z * q) >> 96) - 533845033583426703283633433725380;
            q = ((z * q) >> 96) + 3604857256930695427073651918091429;
            q = ((z * q) >> 96) - 14423608567350463180887372962807573;
            q = ((z * q) >> 96) + 26449188498355588339934803723976023;

            uint256 factor = 3822833074963236453042738258902158003155416615667;
            // The reduced rational and 195 - exponent are nonnegative.
            // forge-lint: disable-next-line(unsafe-typecast)
            return uint256(p / q) * factor >> uint256(195 - exponent);
        }
    }
}
