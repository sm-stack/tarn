// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.33;

import {IPairwords, PairwordsDeploy} from "../pairWords/.adder/out/PairwordsDeploy.sol";
import {IPowerwords, PowerwordsDeploy} from "../powerWords/.adder/out/PowerwordsDeploy.sol";
import {MemoryDeploy} from "../memory/.adder/out/MemoryDeploy.sol";
import {IIdentity, IdentityDeploy} from "../identity/.adder/out/IdentityDeploy.sol";
import {IModexp, ModexpDeploy} from "../modexp/.adder/out/ModexpDeploy.sol";
import {IBn254add, Bn254addDeploy} from "../bn254Add/.adder/out/Bn254addDeploy.sol";
import {IBn254mul, Bn254mulDeploy} from "../bn254Mul/.adder/out/Bn254mulDeploy.sol";
import {IBlake2f, Blake2fDeploy} from "../blake2f/.adder/out/Blake2fDeploy.sol";
import {IKzgpointeval, KzgpointevalDeploy} from "../kzgPointEval/.adder/out/KzgpointevalDeploy.sol";
import {IBls12g1add, Bls12g1addDeploy} from "../bls12G1Add/.adder/out/Bls12g1addDeploy.sol";
import {IBls12g1msm, Bls12g1msmDeploy} from "../bls12G1Msm/.adder/out/Bls12g1msmDeploy.sol";
import {IBls12g2add, Bls12g2addDeploy} from "../bls12G2Add/.adder/out/Bls12g2addDeploy.sol";
import {IBls12g2msm, Bls12g2msmDeploy} from "../bls12G2Msm/.adder/out/Bls12g2msmDeploy.sol";
import {IBls12mapfptog1, Bls12mapfptog1Deploy} from "../bls12MapFpToG1/.adder/out/Bls12mapfptog1Deploy.sol";
import {IBls12mapfp2tog2, Bls12mapfp2tog2Deploy} from "../bls12MapFp2ToG2/.adder/out/Bls12mapfp2tog2Deploy.sol";
import {IPrecompiles, PrecompilesDeploy} from "../.adder/out/PrecompilesDeploy.sol";
import {IGroth, GrothDeploy} from "../groth/.adder/out/GrothDeploy.sol";
import {IBls, BlsDeploy} from "../bls/.adder/out/BlsDeploy.sol";
import {IRipemd, RipemdDeploy} from "../ripemd/.adder/out/RipemdDeploy.sol";

// Native Osaka reference calls. Fixtures come from go-ethereum
// core/vm/testdata/precompiles, with file and case names below.
contract OsakaVectors {
    IPrecompiles api;
    IGroth groth;
    IBls bls;
    IRipemd ripemd;

    function setUp() public {
        api = PrecompilesDeploy.deploy();
        groth = GrothDeploy.deploy();
        bls = BlsDeploy.deploy();
        ripemd = RipemdDeploy.deploy();
    }

    function test_liveArray() public {
        require(MemoryDeploy.deploy().shaPair(3, 7) == sha256(abi.encode(uint256(3), uint256(7))));
    }

    function entryFor(uint160 target) internal returns (address, bytes4) {
        if (target == 4) return (address(IdentityDeploy.deploy()), IIdentity.run.selector);
        if (target == 5) return (address(ModexpDeploy.deploy()), IModexp.run.selector);
        if (target == 6) return (address(Bn254addDeploy.deploy()), IBn254add.run.selector);
        if (target == 7) return (address(Bn254mulDeploy.deploy()), IBn254mul.run.selector);
        if (target == 9) return (address(Blake2fDeploy.deploy()), IBlake2f.run.selector);
        if (target == 10) return (address(KzgpointevalDeploy.deploy()), IKzgpointeval.run.selector);
        if (target == 11) return (address(Bls12g1addDeploy.deploy()), IBls12g1add.run.selector);
        if (target == 12) return (address(Bls12g1msmDeploy.deploy()), IBls12g1msm.run.selector);
        if (target == 13) return (address(Bls12g2addDeploy.deploy()), IBls12g2add.run.selector);
        if (target == 14) return (address(Bls12g2msmDeploy.deploy()), IBls12g2msm.run.selector);
        if (target == 16) return (address(Bls12mapfptog1Deploy.deploy()), IBls12mapfptog1.run.selector);
        if (target == 17) return (address(Bls12mapfp2tog2Deploy.deploy()), IBls12mapfp2tog2.run.selector);
        revert("unknown target");
    }

    function check(uint160 target, bytes memory input, bytes memory expected) internal {
        (bool ok, bytes memory result) = address(target).staticcall(input);
        require(ok && result.length == expected.length && keccak256(result) == keccak256(expected));
        if (target >= 4 && target <= 17 && target != 8 && target != 15) {
            (address entry, bytes4 selector) = entryFor(target);
            bytes memory args = target == 4 || target == 5 || target == 9 || target == 10 ? abi.encode(input) : input;
            (ok, result) = entry.staticcall(bytes.concat(selector, args));
            if (target == 4) expected = abi.encode(bytes32(expected));
            require(ok && keccak256(result) == keccak256(expected), "wide call");
        }
        if (target == 2) require(api.hashInput(input) == bytes32(expected));
        if (target == 3) require(ripemd.ripemd(input) == uint256(bytes32(expected)));
        if (target == 15) require(bls.blsPairing(input) == (uint256(bytes32(expected)) == 1));
        if (target == 1 || target == 256) {
            bytes4 selector = target == 1 ? api.recover.selector : api.verifyP256.selector;
            (ok, result) = address(api).staticcall(bytes.concat(selector, input));
            require(ok && keccak256(result) == keccak256(expected), "signature");
        }
    }

    // ValidKey
    function test_ecRecover() public {
        check(1, hex"18c547e4f7b0f325ad1e56f57e26c745b09a3e503d86e00e5255ff7f715d3d1c000000000000000000000000000000000000000000000000000000000000001c73b1693892219d736caba55bdb67216e485557ea6b6af75f37096c9aa6a5a75feeb940b1d03b21e36b0e47e79769f095fe2ab855bd91e3a38756b7d75a9c4549", hex"000000000000000000000000a94f5374fce5edbc8e2a8697c15331677e6ebf0b");
    }

    // abc
    function test_sha256() public {
        check(2, hex"616263", hex"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    }

    // abc
    function test_ripemd160() public {
        check(3, hex"616263", hex"0000000000000000000000008eb208f7e05d987a9b044a8e98c6b087f15a0bfc");
    }

    // abc
    function test_identity() public {
        check(4, hex"616263", hex"616263");
    }

    // Same base and modulus with the one-byte exponent expanded to a full limb.
    function test_modexpArray() public {
        bytes memory input = hex"000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000040e09ad9675465c53a109fac66a445c91b292d2bb2c5268addb30cd82f80fcb0033ff97c80a5fc6f39193ae969c6ede6710a6b7ac27078a06d90ef1c72e5c85fb50000000000000000000000000000000000000000000000000000000000000002fc9e1f6beb81516545975218075ec2af118cd8798df6e08a147c60fd6095ac2bb02c2908cf4dd7c81f11c289e4bce98f3553768f392a80ce22bf5c4f4a248c6b";
        (bool ok, bytes memory expected) = address(5).staticcall(input);
        require(ok && expected.length == 64);
        (bool passed, bytes memory answer) =
            address(PowerwordsDeploy.deploy()).staticcall(bytes.concat(IPowerwords.run.selector, input));
        require(passed && keccak256(answer) == keccak256(expected));
    }

    // nagydani-1-square
    function test_modexp_eip7883() public {
        check(5, hex"000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000040e09ad9675465c53a109fac66a445c91b292d2bb2c5268addb30cd82f80fcb0033ff97c80a5fc6f39193ae969c6ede6710a6b7ac27078a06d90ef1c72e5c85fb502fc9e1f6beb81516545975218075ec2af118cd8798df6e08a147c60fd6095ac2bb02c2908cf4dd7c81f11c289e4bce98f3553768f392a80ce22bf5c4f4a248c6b", hex"60008f1614cc01dcfb6bfb09c625cf90b47d4468db81b5f8b7a39d42f332eab9b2da8f2d95311648a8f243f4bb13cfb3d8f7f2a3c014122ebb3ed41b02783adc");
    }

    // chfast1
    function test_bn256Add() public {
        check(6, hex"18b18acfb4c2c30276db5411368e7185b311dd124691610c5d3b74034e093dc9063c909c4720840cb5134cb9f59fa749755796819658d32efc0d288198f3726607c2b7f58a84bd6145f00c9c2bc0bb1a187f20ff2c92963a88019e7c6a014eed06614e20c147e940f2d70da3f74c9a17df361706a4485c742bd6788478fa17d7", hex"2243525c5efd4b9c3d3c45ac0ca3fe4dd85e830a4ce6b65fa1eeaee202839703301d1d33be6da8e509df21cc35964723180eed7532537db9ae5e7d48f195c915");
    }

    // chfast1
    function test_bn256ScalarMul() public {
        check(7, hex"2bd3e6d0f3b142924f5ca7b49ce5b9d54c4703d7ae5648e61d02268b1a0a9fb721611ce0a6af85915e2f1d70300909ce2e49dfad4a4619c8390cae66cefdb20400000000000000000000000000000000000000000000000011138ce750fa15c2", hex"070a8d6a982153cae4be29d434e8faef8a47b274a053f5a4ee2a6c9c13c31e5c031b8ce914eba3a9ffb989f9cdd5b0f01943074bf4f0f315690ec3cec6981afc");
    }

    // snarkjs test/groth16, e(-A,B) e(alpha,beta) e(vk_x,gamma) e(C,delta)
    function test_groth16() public {
        bytes memory input = hex"13ab2d8606041941b0bcbe2cfcfc2fdf5aef35ff88748aded8b6dd345a317614149498d54e42d70cc56cd69dae7932d46b749d47656b194410362e4a40b0bfe72ed182a4d716dc06feb64672a7b1085a92279c5f12ed4311cdabf11f3c03c318138558e95835cfc317ccb2706141f63b210eb31a5995a61e06c54c573d2bd6c425986a2541ce5f826a6f3428af821e96987860af2059f55ffaedbf7e1688d1d405a3633e27cd4490b9684e17cd4e469c09334b0292162d665cc5f2f36bc3a6cc06ee523de5c1c4df5a518a33e2d61b2598e445c09d3c672c0ef82b3d715f9f4d089af6830376015752f1f15e53702bf574f3c60b7ceec80d7c49587a74b0fb450d6af11881be897011d8a1da8913ca9ae56c79680a016cee9e27af1fb557f8e92b6cbfbfeeae17af95ca2a3ef92d8ab9e24a5aa2e3fd46a613ba7559e5df34e400e410480831078698b793052eaa5d92997461469135f67dd608482ef49db3a421bb27c30d103a187f09325c6c73d47d5360dc3f0383fcd1a039a41ba3bb23781d9c230dac88a5ecc183f98f66b6b213e08f42077bb492861bc6df578ed298501ed78c06ba54325b4da30b952b17f183b23e11b35f115bbaa4f4ee37b135d05a198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c21800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa0092f97baf233012658c8bea58d75b15dab179f0b4618059b556ba92a36a1ea71ce5fe89aea0287a80b755741e28dca7b6bb1253f00de296467dc32b379aa6d8198e9393920d483a7260bfb731fb5d25f1aa493335a9e71297e485b7aef312c21800deef121f1e76426a00665e5c4479674322d4f75edadd46debd5cd992f6ed090689d0585ff075ec9e99ad690c3395bc4b313370b38ef355acdadcd122975b12c85ea5db8c6deb4aab71808dcb408fe3d1e7690c43d37b4ce6cc0166fa7daa";
        check(8, input, abi.encode(true));
        require(groth.groth16(input));
        (bool passed, bytes memory answer) =
            address(PairwordsDeploy.deploy()).staticcall(bytes.concat(IPairwords.run.selector, input));
        require(passed && abi.decode(answer, (bool)));
        // The inner call cannot pay the pairing charge. A false result would be a bug.
        (bool ok,) = address(groth).staticcall{gas: 100000}(abi.encodeCall(groth.groth16, (input)));
        require(!ok);
    }

    function test_invalidSignatures() public view {
        (bool ok,) = address(api).staticcall(abi.encodeCall(api.recover, (0, 0, 0, 0)));
        require(!ok && !api.verifyP256(0, 0, 0, 0, 0));
    }

    function test_badBlakeSize() public {
        (address entry, bytes4 selector) = entryFor(9);
        (bool ok,) = entry.staticcall{gas: 100000}(abi.encodeWithSelector(selector, new bytes(214)));
        require(!ok);
    }

    // vector 5
    function test_blake2F() public {
        check(9, hex"0000000c48c9bdf267e6096a3ba7ca8485ae67bb2bf894fe72f36e3cf1361d5f3af54fa5d182e6ad7f520e511f6c3e2b8c68059b6bbd41fbabd9831f79217e1319cde05b61626300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000001", hex"ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923");
    }

    // pointEvaluation1
    function test_pointEvaluation() public {
        check(10, hex"01e798154708fe7789429634053cbf9f99b619f9f084048927333fce637f549b564c0a11a0f704f4fc3e8acfe0f8245f0ad1347b378fbf96e206da11a5d3630624d25032e67a7e6a4910df5834b8fe70e6bcfeeac0352434196bdf4b2485d5a18f59a8d2a1a625a17f3fea0fe5eb8c896db3764f3185481bc22f91b4aaffcca25f26936857bc3a7c2539ea8ec3a952b7873033e038326e87ed3e1276fd140253fa08e9fc25fb2d9a98527fc22a2c9612fbeafdad446cbc7bcdbdcd780af2c16a", hex"000000000000000000000000000000000000000000000000000000000000100073eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001");
    }

    // bls_g1add_(2*g1+3*g1=5*g1)
    function test_blsG1Add() public {
        check(11, hex"000000000000000000000000000000000572cbea904d67468808c8eb50a9450c9721db309128012543902d0ac358a62ae28f75bb8f1c7c42c39a8c5529bf0f4e00000000000000000000000000000000166a9d8cabc673a322fda673779d8e3822ba3ecb8670e461f73bb9021d5fd76a4c56d9d4cd16bd1bba86881979749d280000000000000000000000000000000009ece308f9d1f0131765212deca99697b112d61f9be9a5f1f3780a51335b3ff981747a0b2ca2179b96d2c0c9024e522400000000000000000000000000000000032b80d3a6f5b09f8a84623389c5f80ca69a0cddabc3097f9d9c27310fd43be6e745256c634af45ca3473b0590ae30d1", hex"0000000000000000000000000000000010e7791fb972fe014159aa33a98622da3cdc98ff707965e536d8636b5fcc5ac7a91a8c46e59a00dca575af0f18fb13dc0000000000000000000000000000000016ba437edcc6551e30c10512367494bfb6b01cc6681e8a4c3cd2501832ab5c4abc40b4578b85cbaffbf0bcd70d67c6e2");
    }

    // bls_g1multiexp_single
    function test_blsG1MultiExp() public {
        check(12, hex"0000000000000000000000000000000017f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb0000000000000000000000000000000008b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e10000000000000000000000000000000000000000000000000000000000000011", hex"000000000000000000000000000000001098f178f84fc753a76bb63709e9be91eec3ff5f7f3a5f4836f34fe8a1a6d6c5578d8fd820573cef3a01e2bfef3eaf3a000000000000000000000000000000000ea923110b733b531006075f796cc9368f2477fe26020f465468efbb380ce1f8eebaf5c770f31d320f9bd378dc758436");
    }

    // bls_g2add_(2*g2+3*g2=5*g2)
    function test_blsG2Add() public {
        check(13, hex"000000000000000000000000000000001638533957d540a9d2370f17cc7ed5863bc0b995b8825e0ee1ea1e1e4d00dbae81f14b0bf3611b78c952aacab827a053000000000000000000000000000000000a4edef9c1ed7f729f520e47730a124fd70662a904ba1074728114d1031e1572c6c886f6b57ec72a6178288c47c33577000000000000000000000000000000000468fb440d82b0630aeb8dca2b5256789a66da69bf91009cbfe6bd221e47aa8ae88dece9764bf3bd999d95d71e4c9899000000000000000000000000000000000f6d4552fa65dd2638b361543f887136a43253d9c66c411697003f7a13c308f5422e1aa0a59c8967acdefd8b6e36ccf300000000000000000000000000000000122915c824a0857e2ee414a3dccb23ae691ae54329781315a0c75df1c04d6d7a50a030fc866f09d516020ef82324afae0000000000000000000000000000000009380275bbc8e5dcea7dc4dd7e0550ff2ac480905396eda55062650f8d251c96eb480673937cc6d9d6a44aaa56ca66dc000000000000000000000000000000000b21da7955969e61010c7a1abc1a6f0136961d1e3b20b1a7326ac738fef5c721479dfd948b52fdf2455e44813ecfd8920000000000000000000000000000000008f239ba329b3967fe48d718a36cfe5f62a7e42e0bf1c1ed714150a166bfbd6bcf6b3b58b975b9edea56d53f23a0e849", hex"000000000000000000000000000000000411a5de6730ffece671a9f21d65028cc0f1102378de124562cb1ff49db6f004fcd14d683024b0548eff3d1468df26880000000000000000000000000000000000fb837804dba8213329db46608b6c121d973363c1234a86dd183baff112709cf97096c5e9a1a770ee9d7dc641a894d60000000000000000000000000000000019b5e8f5d4a72f2b75811ac084a7f814317360bac52f6aab15eed416b4ef9938e0bdc4865cc2c4d0fd947e7c6925fd1400000000000000000000000000000000093567b4228be17ee62d11a254edd041ee4b953bffb8b8c7f925bd6662b4298bac2822b446f5b5de3b893e1be5aa4986");
    }

    // bls_g2multiexp_single
    function test_blsG2MultiExp() public {
        check(14, hex"00000000000000000000000000000000024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb80000000000000000000000000000000013e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e000000000000000000000000000000000ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801000000000000000000000000000000000606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be0000000000000000000000000000000000000000000000000000000000000011", hex"000000000000000000000000000000000ef786ebdcda12e142a32f091307f2fedf52f6c36beb278b0007a03ad81bf9fee3710a04928e43e541d02c9be44722e8000000000000000000000000000000000d05ceb0be53d2624a796a7a033aec59d9463c18d672c451ec4f2e679daef882cab7d8dd88789065156a1340ca9d426500000000000000000000000000000000118ed350274bc45e63eaaa4b8ddf119b3bf38418b5b9748597edfc456d9bc3e864ec7283426e840fd29fa84e7d89c934000000000000000000000000000000001594b866a28946b6d444bf0481558812769ea3222f5dfc961ca33e78e0ea62ee8ba63fd1ece9cc3e315abfa96d536944");
    }

    // bls_pairing_e(2*G1,3*G2)=e(6*G1,G2)
    function test_blsPairing() public {
        check(15, hex"000000000000000000000000000000000572cbea904d67468808c8eb50a9450c9721db309128012543902d0ac358a62ae28f75bb8f1c7c42c39a8c5529bf0f4e00000000000000000000000000000000166a9d8cabc673a322fda673779d8e3822ba3ecb8670e461f73bb9021d5fd76a4c56d9d4cd16bd1bba86881979749d2800000000000000000000000000000000122915c824a0857e2ee414a3dccb23ae691ae54329781315a0c75df1c04d6d7a50a030fc866f09d516020ef82324afae0000000000000000000000000000000009380275bbc8e5dcea7dc4dd7e0550ff2ac480905396eda55062650f8d251c96eb480673937cc6d9d6a44aaa56ca66dc000000000000000000000000000000000b21da7955969e61010c7a1abc1a6f0136961d1e3b20b1a7326ac738fef5c721479dfd948b52fdf2455e44813ecfd8920000000000000000000000000000000008f239ba329b3967fe48d718a36cfe5f62a7e42e0bf1c1ed714150a166bfbd6bcf6b3b58b975b9edea56d53f23a0e8490000000000000000000000000000000006e82f6da4520f85c5d27d8f329eccfa05944fd1096b20734c894966d12a9e2a9a9744529d7212d33883113a0cadb9090000000000000000000000000000000017d81038f7d60bee9110d9c0d6d1102fe2d998c957f28e31ec284cc04134df8e47e8f82ff3af2e60a6d9688a4563477c00000000000000000000000000000000024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb80000000000000000000000000000000013e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e000000000000000000000000000000000d1b3cc2c7027888be51d9ef691d77bcb679afda66c73f17f9ee3837a55024f78c71363275a75d75d86bab79f74782aa0000000000000000000000000000000013fa4d4a0ad8b1ce186ed5061789213d993923066dddaf1040bc3ff59f825c78df74f2d75467e25e0f55f8a00fa030ed", hex"0000000000000000000000000000000000000000000000000000000000000001");
    }

    // matter_fp_to_g1_0
    function test_blsMapG1() public {
        check(16, hex"0000000000000000000000000000000014406e5bfb9209256a3820879a29ac2f62d6aca82324bf3ae2aa7d3c54792043bd8c791fccdb080c1a52dc68b8b69350", hex"000000000000000000000000000000000d7721bcdb7ce1047557776eb2659a444166dc6dd55c7ca6e240e21ae9aa18f529f04ac31d861b54faf3307692545db700000000000000000000000000000000108286acbdf4384f67659a8abe89e712a504cb3ce1cba07a716869025d60d499a00d1da8cdc92958918c222ea93d87f0");
    }

    // matter_fp2_to_g2_0
    function test_blsMapG2() public {
        check(17, hex"0000000000000000000000000000000014406e5bfb9209256a3820879a29ac2f62d6aca82324bf3ae2aa7d3c54792043bd8c791fccdb080c1a52dc68b8b69350000000000000000000000000000000000e885bb33996e12f07da69073e2c0cc880bc8eff26d2a724299eb12d54f4bcf26f4748bb020e80a7e3794a7b0e47a641", hex"000000000000000000000000000000000d029393d3a13ff5b26fe52bd8953768946c5510f9441f1136f1e938957882db6adbd7504177ee49281ecccba596f2bf000000000000000000000000000000001993f668fb1ae603aefbb1323000033fcb3b65d8ed3bf09c84c61e27704b745f540299a1872cd697ae45a5afd780f1d600000000000000000000000000000000079cb41060ef7a128d286c9ef8638689a49ca19da8672ea5c47b6ba6dbde193ee835d3b87a76a689966037c07159c10d0000000000000000000000000000000017c688ae9a8b59a7069c27f2d58dd2196cb414f4fb89da8510518a1142ab19d158badd1c3bad03408fafb1669903cd6c");
    }

    // CallP256Verify
    function test_p256Verify() public {
        check(256, hex"4cee90eb86eaa050036147a12d49004b6b9c72bd725d39d4785011fe190f0b4da73bd4903f0ce3b639bbbf6e8e80d16931ff4bcf5993d58468e8fb19086e8cac36dbcd03009df8c59286b162af3bd7fcc0450c9aa81be5d10d312af6c66b1d604aebd3099c618202fcfe16ae7770b0c49ab5eadf74b754204a3bb6060e44eff37618b065f9832de4ca6ca971a7a1adc826d0f7c00181a5fb2ddf79ae00b4e10e", hex"0000000000000000000000000000000000000000000000000000000000000001");
    }
}
