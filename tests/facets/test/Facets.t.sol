// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.20;

// `tarn build` writes this file, with the router and the facets it proved.
import {IFacets, FacetsDeploy} from "../out/FacetsDeploy.sol";

contract Feed {
    fallback() external {
        assembly {
            mstore(0, 7777)
            return(0, 32)
        }
    }
}

contract Heir {
    receive() external payable {}
}

contract FacetsTest {
    IFacets made;

    function setUp() external {
        made = FacetsDeploy.deploy(address(this), 1000);
    }

    /// Each method once: those in a facet and those that stay in the router.
    function testEveryMethod() external {
        require(made.deposit(600) == 600 && made.total() == 600, "deposit");
        require(made.balanceOf(address(this)) == 600 && made.shares(address(this)) == 600, "two names of one body");

        made.setFeed(address(new Feed()));
        require(made.price() == 7777, "a facet asks another contract");

        made.force(5);
        require(made.total() == 5, "force");

        Heir heir = new Heir();
        made.sweep(address(heir));
        made.close(address(heir));
    }

    /// The data of a revert in a facet is that of the contract.
    function testErrors() external {
        (bool ok, bytes memory data) = address(made).call(abi.encodeCall(made.deposit, (1001)));
        require(!ok && keccak256(data) == keccak256(abi.encodeWithSelector(IFacets.OverCap.selector, 1001, 1000)), "OverCap");

        (ok, data) = address(made).call(abi.encodeCall(made.force, (1001)));
        require(!ok && data.length == 0 && made.total() == 0, "a revert with no data, and nothing stored");
    }

    /// The facets are on the chain by now, and a second router uses them.
    function testTwoRoutersShareTheFacets() external {
        IFacets other = FacetsDeploy.deploy(address(this), 10);

        made.deposit(600);

        require(address(other) != address(made) && other.total() == 0, "storage is of the router");
        (bool ok,) = address(other).call(abi.encodeCall(other.deposit, (11)));
        require(!ok, "each router has its own cap");
    }
}
