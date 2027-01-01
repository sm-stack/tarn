// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// The code of Seaport 1.6 behind the methods that Main.lean has, and nothing
// else of it. Each method has the body that `Consideration.sol` gives
// it, and the name is that of `Seaport.sol`. All that they call is the original,
// unchanged. The full contract is compared as well.
import {BasicOrderFulfiller} from "seaport-core/src/lib/BasicOrderFulfiller.sol";
import {BasicOrderParameters, Order, OrderComponents} from "seaport-types/src/lib/ConsiderationStructs.sol";
import {CalldataPointer, CalldataStart} from "seaport-types/src/helpers/PointerLibraries.sol";
import {OrderParameters_counter_offset} from "seaport-types/src/lib/ConsiderationConstants.sol";

contract SeaportP1 is BasicOrderFulfiller {
    constructor(address conduitController) BasicOrderFulfiller(conduitController) {}

    receive() external payable {
        _assertAcceptingNativeTokens();
    }

    function fulfillBasicOrder(BasicOrderParameters calldata) external payable returns (bool fulfilled) {
        fulfilled = _validateAndFulfillBasicOrder();
    }

    function fulfillBasicOrder_efficient_6GL6yc(BasicOrderParameters calldata)
        external
        payable
        returns (bool fulfilled)
    {
        fulfilled = _validateAndFulfillBasicOrder();
    }

    function cancel(OrderComponents[] calldata orders) external returns (bool cancelled) {
        cancelled = _cancel(orders);
    }

    function validate(Order[] calldata) external returns (bool) {
        return _validate(_toOrdersReturnType(_decodeOrders)(CalldataStart.pptr()));
    }

    function getOrderHash(OrderComponents calldata) external view returns (bytes32 orderHash) {
        CalldataPointer orderPointer = CalldataStart.pptr();
        orderHash = _deriveOrderHash(
            _toOrderParametersReturnType(_decodeOrderComponentsAsOrderParameters)(orderPointer),
            orderPointer.offset(OrderParameters_counter_offset).readUint256()
        );
    }

    function incrementCounter() external returns (uint256 newCounter) {
        newCounter = _incrementCounter();
    }

    function getOrderStatus(bytes32 orderHash)
        external
        view
        returns (bool isValidated, bool isCancelled, uint256 totalFilled, uint256 totalSize)
    {
        return _getOrderStatus(orderHash);
    }

    function getCounter(address offerer) external view returns (uint256 counter) {
        counter = _getCounter(offerer);
    }

    function information()
        external
        view
        returns (string memory version, bytes32 domainSeparator, address conduitController)
    {
        return _information();
    }

    function getContractOffererNonce(address contractOfferer) external view returns (uint256 nonce) {
        nonce = _contractNonces[contractOfferer];
    }

    function name() external pure returns (string memory) {
        return _name();
    }

    function _name() internal pure override returns (string memory) {
        assembly {
            mstore(0x20, 0x20)
            mstore(0x47, 0x07536561706f7274)
            return(0x20, 0x60)
        }
    }

    function _nameString() internal pure override returns (string memory) {
        return "Seaport";
    }
}
