// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// `a * b / d` in full precision, in Solidity: Uniswap v3's `FullMath.mulDiv`
/// (MIT; after Remco Bloemen, https://xn--2-umb.com/21/muldiv), with the
/// unary minus written as a subtraction for Solidity 0.8.
contract MulDiv {
    function mulDiv(uint256 a, uint256 b, uint256 denominator) external pure returns (uint256 result) {
        unchecked {
            // 512-bit multiply [prod1 prod0] = a * b, from the product modulo
            // 2**256 and modulo 2**256 - 1.
            uint256 prod0;
            uint256 prod1;
            assembly {
                let mm := mulmod(a, b, not(0))
                prod0 := mul(a, b)
                prod1 := sub(sub(mm, prod0), lt(mm, prod0))
            }

            // Handle non-overflow cases, 256 by 256 division.
            if (prod1 == 0) {
                require(denominator > 0);
                assembly {
                    result := div(prod0, denominator)
                }
                return result;
            }

            // Make sure the result is less than 2**256.
            require(denominator > prod1);

            // Make division exact by subtracting the remainder from [prod1 prod0].
            uint256 remainder;
            assembly {
                remainder := mulmod(a, b, denominator)
            }
            assembly {
                prod1 := sub(prod1, gt(remainder, prod0))
                prod0 := sub(prod0, remainder)
            }

            // Factor powers of two out of denominator.
            uint256 twos = (0 - denominator) & denominator;
            assembly {
                denominator := div(denominator, twos)
            }
            assembly {
                prod0 := div(prod0, twos)
            }
            // Shift in bits from prod1 into prod0.
            assembly {
                twos := add(div(sub(0, twos), twos), 1)
            }
            prod0 |= prod1 * twos;

            // Invert denominator mod 2**256 by Newton-Raphson.
            uint256 inv = (3 * denominator) ^ 2;
            inv *= 2 - denominator * inv; // inverse mod 2**8
            inv *= 2 - denominator * inv; // inverse mod 2**16
            inv *= 2 - denominator * inv; // inverse mod 2**32
            inv *= 2 - denominator * inv; // inverse mod 2**64
            inv *= 2 - denominator * inv; // inverse mod 2**128
            inv *= 2 - denominator * inv; // inverse mod 2**256

            result = prod0 * inv;
            return result;
        }
    }
}

/// The same function written by hand in Yul, in the manner of Solady's
/// `fullMulDiv`: one function body, no Solidity variables, the selector
/// taken as given.
contract MulDivYul {
    fallback() external {
        assembly {
            let a := calldataload(4)
            let b := calldataload(36)
            let d := calldataload(68)
            let z := mul(a, b)
            let mm := mulmod(a, b, not(0))
            let p1 := sub(mm, add(z, lt(mm, z)))
            if iszero(gt(d, p1)) { revert(0, 0) }
            if iszero(p1) {
                mstore(0, div(z, d))
                return(0, 32)
            }
            let r := mulmod(a, b, d)
            let t := and(d, sub(0, d))
            d := div(d, t)
            let inv := xor(2, mul(3, d))
            inv := mul(inv, sub(2, mul(d, inv)))
            inv := mul(inv, sub(2, mul(d, inv)))
            inv := mul(inv, sub(2, mul(d, inv)))
            inv := mul(inv, sub(2, mul(d, inv)))
            inv := mul(inv, sub(2, mul(d, inv)))
            z := mul(
                or(mul(sub(p1, gt(r, z)), add(div(sub(0, t), t), 1)), div(sub(z, r), t)),
                mul(sub(2, mul(d, inv)), inv)
            )
            mstore(0, z)
            return(0, 32)
        }
    }
}

/// `mulDiv` without the check that the quotient fits: what the function of
/// `MulDivPlain.lean` computes, on every input.
contract MulDivUnchecked {
    fallback() external {
        assembly {
            let a := calldataload(4)
            let b := calldataload(36)
            let d := calldataload(68)
            let z := mul(a, b)
            let mm := mulmod(a, b, not(0))
            let p1 := sub(mm, add(z, lt(mm, z)))
            if iszero(p1) {
                mstore(0, div(z, d))
                return(0, 32)
            }
            let r := mulmod(a, b, d)
            let t := and(d, sub(0, d))
            d := div(d, t)
            let inv := xor(2, mul(3, d))
            inv := mul(inv, sub(2, mul(d, inv)))
            inv := mul(inv, sub(2, mul(d, inv)))
            inv := mul(inv, sub(2, mul(d, inv)))
            inv := mul(inv, sub(2, mul(d, inv)))
            inv := mul(inv, sub(2, mul(d, inv)))
            z := mul(
                or(mul(sub(p1, gt(r, z)), add(div(sub(0, t), t), 1)), div(sub(z, r), t)),
                mul(sub(2, mul(d, inv)), inv)
            )
            mstore(0, z)
            return(0, 32)
        }
    }
}
