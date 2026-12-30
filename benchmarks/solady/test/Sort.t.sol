// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

import {Beside} from "./Beside.sol";

contract SortTest is Beside {
    string constant SORTED = "isSorted(uint256[])";
    string constant STRICT = "isSortedAndUniquified(uint256[])";
    string constant SEARCH = "searchSorted(uint256[],uint256)";
    string constant IN = "inSorted(uint256[],uint256)";
    string constant INSERTION = "insertionSort(uint256[])";
    string constant SORT = "sort(uint256[])";
    string constant TWICE = "hasDuplicate(uint256[])";
    string constant COPY = "copy(uint256[])";
    string constant REVERSE = "reverse(uint256[])";
    string constant UNIQUIFY = "uniquifySorted(uint256[])";
    string constant DIFFERENCE = "difference(uint256[],uint256[])";
    string constant INTERSECTION = "intersection(uint256[],uint256[])";
    string constant UNION = "union(uint256[],uint256[])";

    function setUp() public {
        install("sort", "Sort");
    }

    /// Words of any size below `top`, and all of them where it is 0.
    function some(uint256 seed, uint256 n, uint256 top) private pure returns (uint256[] memory a) {
        a = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            a[i] = sized(uint256(keccak256(abi.encode(seed, i))));
            if (top != 0) a[i] %= top;
        }
    }

    function sorted(uint256[] memory a) private pure returns (uint256[] memory) {
        for (uint256 i = 1; i < a.length; i++) {
            for (uint256 j = i; j > 0 && a[j - 1] > a[j]; j--) {
                (a[j - 1], a[j]) = (a[j], a[j - 1]);
            }
        }
        return a;
    }

    function has(uint256[] memory a, uint256 x) private pure returns (bool) {
        for (uint256 i = 0; i < a.length; i++) {
            if (a[i] == x) return true;
        }
        return false;
    }

    function flag(string memory method, bytes memory args, bool wanted) private view {
        (bool ok, bytes memory out) = same(method, args);
        require(ok && abi.decode(out, (bool)) == wanted, method);
    }

    function list(string memory method, bytes memory args) private view returns (uint256[] memory) {
        (bool ok, bytes memory out) = same(method, args);
        require(ok, method);
        return abi.decode(out, (uint256[]));
    }

    function equal(string memory method, uint256[] memory a, uint256[] memory wanted) private view {
        require(keccak256(abi.encode(list(method, abi.encode(a)))) == keccak256(abi.encode(wanted)), method);
    }

    /// What puts an array in order, looks for equal elements and copies it.
    function put(uint256[] memory a) private view {
        bool twice = false;
        for (uint256 i = 0; i < a.length; i++) {
            for (uint256 j = 0; j < i; j++) {
                twice = twice || a[i] == a[j];
            }
        }
        flag(TWICE, abi.encode(a), twice);
        equal(COPY, a, a);
        uint256[] memory wanted = sorted(abi.decode(abi.encode(a), (uint256[])));
        equal(INSERTION, a, wanted);
        equal(SORT, a, wanted);
    }

    /// Both ways of `sort`, which has one for more than 24 elements: arrays in no
    /// order, in order, with one element out of its place and from the last to the
    /// first. A small `top` makes many equal.
    function testFuzz_put(uint256 seed, uint8 size, uint8 top) public view {
        uint256[] memory a = some(seed, size % 60, top);
        put(a);
        sorted(a);
        put(a);
        if (a.length == 0) return;
        a[seed % a.length] = sized(~seed);
        put(a);
        put(list(REVERSE, abi.encode(sorted(a))));
    }

    /// Each length on both sides of 24, where `sort` changes its way.
    function test_lengths() public view {
        for (uint256 n = 0; n < 70; n++) {
            this.length(n);
        }
    }

    function length(uint256 n) external view {
        put(some(n, n, 0));
        put(some(n, n, n / 2));
        put(steps(n, 1));
        put(list(REVERSE, abi.encode(steps(n, 1))));
    }

    /// What each method answers, for an array in order or not.
    function one(uint256[] memory a) private view {
        bool rises = true;
        bool strict = true;
        for (uint256 i = 1; i < a.length; i++) {
            rises = rises && a[i - 1] <= a[i];
            strict = strict && a[i - 1] < a[i];
        }
        flag(SORTED, abi.encode(a), rises);
        flag(STRICT, abi.encode(a), strict);
        uint256[] memory back = list(REVERSE, abi.encode(a));
        require(back.length == a.length, "reverse");
        for (uint256 i = 0; i < a.length; i++) {
            require(back[i] == a[a.length - 1 - i], "reverse");
        }
        uint256[] memory once = list(UNIQUIFY, abi.encode(a));
        uint256 n = 0;
        for (uint256 i = 0; i < a.length; i++) {
            if (i > 0 && a[i] == a[i - 1]) continue;
            require(once[n++] == a[i], "uniquifySorted");
        }
        require(once.length == n, "uniquifySorted");
    }

    /// For an array in order the index is that of the element, or of the last
    /// one below it.
    function find(uint256[] memory a, uint256 x) private view {
        bool there = has(a, x);
        flag(IN, abi.encode(a, x), there);
        (bool ok, bytes memory out) = same(SEARCH, abi.encode(a, x));
        (bool found, uint256 index) = abi.decode(out, (bool, uint256));
        require(ok && found == there, "searchSorted");
        if (there) require(a[index] == x, "another element");
        else require(a.length == 0 || x < a[0] ? index == 0 : a[index] < x && (index + 1 == a.length || x < a[index + 1]), "index");
    }

    function testFuzz_one(uint256 seed, uint8 size, uint8 top) public view {
        uint256[] memory a = some(seed, size % 24, top);
        one(a);
        // No array in order, so only that both answer the same.
        same(SEARCH, abi.encode(a, seed % 7));
        same(IN, abi.encode(a, a.length == 0 ? 1 : a[seed % a.length]));
        one(sorted(a));
        find(a, seed);
        find(a, sized(seed));
        for (uint256 i = 0; i < a.length; i += 3) {
            unchecked {
                find(a, a[i]);
                find(a, a[i] - 1);
                find(a, a[i] + 1);
            }
        }
    }

    function joined(uint256[] memory a, uint256[] memory b) private view {
        uint256[] memory d = list(DIFFERENCE, abi.encode(a, b));
        uint256[] memory i = list(INTERSECTION, abi.encode(a, b));
        uint256[] memory u = list(UNION, abi.encode(a, b));
        require(d.length + i.length == a.length && u.length == a.length + b.length - i.length, "lengths");
        for (uint256 k = 0; k < a.length; k++) {
            require(has(b, a[k]) ? has(i, a[k]) && !has(d, a[k]) : has(d, a[k]) && !has(i, a[k]), "a");
            require(has(u, a[k]), "union of a");
        }
        for (uint256 k = 0; k < b.length; k++) {
            require(has(u, b[k]), "union of b");
        }
        for (uint256 k = 1; k < u.length; k++) {
            require(u[k - 1] < u[k], "order");
        }
    }

    function testFuzz_two(uint256 seed, uint8 m, uint8 n, uint8 top) public view {
        uint256[] memory a = some(seed, m % 20, top);
        uint256[] memory b = some(~seed, n % 20, top);
        // Not in order, with equal ones: the same steps.
        same(DIFFERENCE, abi.encode(a, b));
        same(INTERSECTION, abi.encode(a, b));
        same(UNION, abi.encode(a, b));
        a = list(UNIQUIFY, abi.encode(sorted(a)));
        b = list(UNIQUIFY, abi.encode(sorted(b)));
        joined(a, b);
        joined(b, a);
        joined(a, a);
        joined(a, new uint256[](0));
        joined(new uint256[](0), a);
    }

    /// All arrays of up to four of the words 0, 1, 2 and the last one.
    function test_edges() public view {
        uint256[4] memory w = [uint256(0), 1, 2, MAX];
        for (uint256 n = 0; n <= 4; n++) {
            for (uint256 k = 0; k < 4 ** n; k++) {
                this.edge(k, n, w);
            }
        }
    }

    function edge(uint256 k, uint256 n, uint256[4] memory w) external view {
        uint256[] memory a = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            a[i] = w[(k >> 2 * i) % 4];
        }
        one(a);
        put(a);
        uint256[] memory b = new uint256[](2);
        (b[0], b[1]) = (1, MAX);
        same(UNION, abi.encode(a, b));
        same(DIFFERENCE, abi.encode(a, b));
        same(INTERSECTION, abi.encode(b, a));
        for (uint256 i = 0; i < 4; i++) {
            same(SEARCH, abi.encode(a, w[i]));
            same(IN, abi.encode(a, w[i]));
        }
        sorted(a);
        for (uint256 i = 0; i < 4; i++) {
            find(a, w[i]);
        }
    }

    /// Offsets and lengths that no encoder writes: Tarn refuses some that solc
    /// takes, with no data, and gives no other answer.
    function testFuzz_encoding(uint256 offset, uint256 length, bytes32 a, bytes32 b) public view {
        encoded(offset, length, a, b);
        encoded(offset % 256, length % 4, a, b);
        encoded(offset % 8 * 32, length % 4, a, b);
        encoded(32, length % 4, a, b);
        encoded(32, sized(length), a, b);
    }

    function encoded(uint256 offset, uint256 length, bytes32 a, bytes32 b) private view {
        bytes memory args = abi.encode(offset, length, a, b);
        string[8] memory methods = [SORTED, STRICT, REVERSE, UNIQUIFY, INSERTION, SORT, TWICE, COPY];
        for (uint256 i = 0; i < 8; i++) {
            (bool taken, bytes memory out) = TARN.staticcall(data(methods[i], args));
            (bool wanted, bytes memory answer) = original(2).staticcall(data(methods[i], args));
            if (taken) {
                require(wanted && keccak256(out) == keccak256(answer), "only Tarn takes it");
            } else {
                require(out.length == 0, "an error of its own");
                require(offset % 32 != 0 || offset < 32 || !wanted, "only solc takes it");
            }
        }
    }

    function test_malformed() public {
        uint256[] memory a = some(1, 2, 0);
        malformed(SORTED, abi.encode(a));
        malformed(SEARCH, abi.encode(a, 1));
        malformed(INSERTION, abi.encode(a));
        malformed(SORT, abi.encode(a));
        malformed(TWICE, abi.encode(a));
        malformed(COPY, abi.encode(a));
        malformed(REVERSE, abi.encode(a));
        malformed(UNION, abi.encode(a, a));
    }

    /// `n` words in order, each `step` above the one before.
    function steps(uint256 n, uint256 step) private pure returns (uint256[] memory a) {
        a = new uint256[](n);
        for (uint256 i = 0; i < n; i++) {
            a[i] = (i + 1) * step;
        }
    }

    function test_gas() public {
        head();
        uint256[4] memory sizes = [uint256(0), 2, 10, 32];
        for (uint256 i = 0; i < 4; i++) {
            each(sizes[i]);
        }
        uint256[] memory none = new uint256[](0);
        ordering(0, "", none);
        row("hasDuplicate, 0", TWICE, abi.encode(none));
        row("copy, 0", COPY, abi.encode(none));
        uint256[5] memory more = [uint256(2), 10, 32, 100, 1000];
        for (uint256 i = 0; i < 5; i++) {
            uint256[] memory a = steps(more[i], 3);
            ordering(more[i], ", in order", a);
            for (uint256 j = 0; j < a.length; j++) {
                a[j] = (a.length - j) * 3;
            }
            ordering(more[i], ", reversed", a);
            for (uint256 j = 0; j < a.length; j++) {
                a[j] = uint256(keccak256(abi.encode(j)));
            }
            ordering(more[i], ", in no order", a);
            string memory size = string.concat(", ", vm.toString(more[i]));
            row(string.concat("hasDuplicate", size), TWICE, abi.encode(a));
            row(string.concat("copy", size), COPY, abi.encode(a));
        }
    }

    function ordering(uint256 n, string memory how, uint256[] memory a) private {
        string memory size = string.concat(", ", vm.toString(n), how);
        row(string.concat("sort", size), SORT, abi.encode(a));
        row(string.concat("insertionSort", size), INSERTION, abi.encode(a));
    }

    function each(uint256 n) private {
        string memory size = string.concat(", ", vm.toString(n));
        uint256[] memory a = steps(n, 3);
        row(string.concat("isSorted", size), SORTED, abi.encode(a));
        row(string.concat("isSortedAndUniquified", size), STRICT, abi.encode(a));
        row(string.concat("searchSorted", size), SEARCH, abi.encode(a, 3));
        row(string.concat("searchSorted", size, ", not there"), SEARCH, abi.encode(a, 4));
        row(string.concat("inSorted", size), IN, abi.encode(a, 3));
        row(string.concat("reverse", size), REVERSE, abi.encode(a));
        row(string.concat("uniquifySorted", size), UNIQUIFY, abi.encode(a));
        row(string.concat("difference", size, " and as many"), DIFFERENCE, abi.encode(a, steps(n, 2)));
        row(string.concat("intersection", size, " and as many"), INTERSECTION, abi.encode(a, steps(n, 2)));
        row(string.concat("union", size, " and as many"), UNION, abi.encode(a, steps(n, 2)));
    }
}
