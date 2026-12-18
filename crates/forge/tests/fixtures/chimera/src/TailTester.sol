// SPDX-License-Identifier: MIT
pragma solidity ^0.8.13;

/// Properties only a state no chain keeps breaks: `poke` makes one in 16 of its calls, and
/// nothing tells that state from the others, so it is lost unless the property runs on it
/// before the chain goes on. Ninety-six other handlers change nothing: they keep no state, so
/// chains stay long, and a chain's random calls are seldom the property.
contract TailTester {
    /// The fuzzers fund the tester as they deploy it (`balanceContract`).
    constructor() payable {}

    uint256 internal x = 1;

    /// Every word it writes has the top bit set, so all look alike to value buckets.
    function poke(uint256 v) public {
        x = uint256(keccak256(abi.encode(v))) | (1 << 255);
    }

    /// FAILS after one poke in 16.
    function holds() public view {
        assert(x % 16 != 0);
    }

    uint256[70] internal pad;

    /// FAILS as `holds` does, but reads 71 slots: too many for a write to trigger it.
    function wide() public view {
        uint256 sum;
        for (uint256 i = 0; i < pad.length; i++) {
            sum += pad[i];
        }
        assert(sum != 0 || x % 16 != 0);
    }

    function n1(uint256 v) public pure returns (uint256) { return v ^ 1; }
    function n2(uint256 v) public pure returns (uint256) { return v ^ 2; }
    function n3(uint256 v) public pure returns (uint256) { return v ^ 3; }
    function n4(uint256 v) public pure returns (uint256) { return v ^ 4; }
    function n5(uint256 v) public pure returns (uint256) { return v ^ 5; }
    function n6(uint256 v) public pure returns (uint256) { return v ^ 6; }
    function n7(uint256 v) public pure returns (uint256) { return v ^ 7; }
    function n8(uint256 v) public pure returns (uint256) { return v ^ 8; }
    function n9(uint256 v) public pure returns (uint256) { return v ^ 9; }
    function n10(uint256 v) public pure returns (uint256) { return v ^ 10; }
    function n11(uint256 v) public pure returns (uint256) { return v ^ 11; }
    function n12(uint256 v) public pure returns (uint256) { return v ^ 12; }
    function n13(uint256 v) public pure returns (uint256) { return v ^ 13; }
    function n14(uint256 v) public pure returns (uint256) { return v ^ 14; }
    function n15(uint256 v) public pure returns (uint256) { return v ^ 15; }
    function n16(uint256 v) public pure returns (uint256) { return v ^ 16; }
    function n17(uint256 v) public pure returns (uint256) { return v ^ 17; }
    function n18(uint256 v) public pure returns (uint256) { return v ^ 18; }
    function n19(uint256 v) public pure returns (uint256) { return v ^ 19; }
    function n20(uint256 v) public pure returns (uint256) { return v ^ 20; }
    function n21(uint256 v) public pure returns (uint256) { return v ^ 21; }
    function n22(uint256 v) public pure returns (uint256) { return v ^ 22; }
    function n23(uint256 v) public pure returns (uint256) { return v ^ 23; }
    function n24(uint256 v) public pure returns (uint256) { return v ^ 24; }
    function n25(uint256 v) public pure returns (uint256) { return v ^ 25; }
    function n26(uint256 v) public pure returns (uint256) { return v ^ 26; }
    function n27(uint256 v) public pure returns (uint256) { return v ^ 27; }
    function n28(uint256 v) public pure returns (uint256) { return v ^ 28; }
    function n29(uint256 v) public pure returns (uint256) { return v ^ 29; }
    function n30(uint256 v) public pure returns (uint256) { return v ^ 30; }
    function n31(uint256 v) public pure returns (uint256) { return v ^ 31; }
    function n32(uint256 v) public pure returns (uint256) { return v ^ 32; }
    function n33(uint256 v) public pure returns (uint256) { return v ^ 33; }
    function n34(uint256 v) public pure returns (uint256) { return v ^ 34; }
    function n35(uint256 v) public pure returns (uint256) { return v ^ 35; }
    function n36(uint256 v) public pure returns (uint256) { return v ^ 36; }
    function n37(uint256 v) public pure returns (uint256) { return v ^ 37; }
    function n38(uint256 v) public pure returns (uint256) { return v ^ 38; }
    function n39(uint256 v) public pure returns (uint256) { return v ^ 39; }
    function n40(uint256 v) public pure returns (uint256) { return v ^ 40; }
    function n41(uint256 v) public pure returns (uint256) { return v ^ 41; }
    function n42(uint256 v) public pure returns (uint256) { return v ^ 42; }
    function n43(uint256 v) public pure returns (uint256) { return v ^ 43; }
    function n44(uint256 v) public pure returns (uint256) { return v ^ 44; }
    function n45(uint256 v) public pure returns (uint256) { return v ^ 45; }
    function n46(uint256 v) public pure returns (uint256) { return v ^ 46; }
    function n47(uint256 v) public pure returns (uint256) { return v ^ 47; }
    function n48(uint256 v) public pure returns (uint256) { return v ^ 48; }
    function n49(uint256 v) public pure returns (uint256) { return v ^ 49; }
    function n50(uint256 v) public pure returns (uint256) { return v ^ 50; }
    function n51(uint256 v) public pure returns (uint256) { return v ^ 51; }
    function n52(uint256 v) public pure returns (uint256) { return v ^ 52; }
    function n53(uint256 v) public pure returns (uint256) { return v ^ 53; }
    function n54(uint256 v) public pure returns (uint256) { return v ^ 54; }
    function n55(uint256 v) public pure returns (uint256) { return v ^ 55; }
    function n56(uint256 v) public pure returns (uint256) { return v ^ 56; }
    function n57(uint256 v) public pure returns (uint256) { return v ^ 57; }
    function n58(uint256 v) public pure returns (uint256) { return v ^ 58; }
    function n59(uint256 v) public pure returns (uint256) { return v ^ 59; }
    function n60(uint256 v) public pure returns (uint256) { return v ^ 60; }
    function n61(uint256 v) public pure returns (uint256) { return v ^ 61; }
    function n62(uint256 v) public pure returns (uint256) { return v ^ 62; }
    function n63(uint256 v) public pure returns (uint256) { return v ^ 63; }
    function n64(uint256 v) public pure returns (uint256) { return v ^ 64; }
    function n65(uint256 v) public pure returns (uint256) { return v ^ 65; }
    function n66(uint256 v) public pure returns (uint256) { return v ^ 66; }
    function n67(uint256 v) public pure returns (uint256) { return v ^ 67; }
    function n68(uint256 v) public pure returns (uint256) { return v ^ 68; }
    function n69(uint256 v) public pure returns (uint256) { return v ^ 69; }
    function n70(uint256 v) public pure returns (uint256) { return v ^ 70; }
    function n71(uint256 v) public pure returns (uint256) { return v ^ 71; }
    function n72(uint256 v) public pure returns (uint256) { return v ^ 72; }
    function n73(uint256 v) public pure returns (uint256) { return v ^ 73; }
    function n74(uint256 v) public pure returns (uint256) { return v ^ 74; }
    function n75(uint256 v) public pure returns (uint256) { return v ^ 75; }
    function n76(uint256 v) public pure returns (uint256) { return v ^ 76; }
    function n77(uint256 v) public pure returns (uint256) { return v ^ 77; }
    function n78(uint256 v) public pure returns (uint256) { return v ^ 78; }
    function n79(uint256 v) public pure returns (uint256) { return v ^ 79; }
    function n80(uint256 v) public pure returns (uint256) { return v ^ 80; }
    function n81(uint256 v) public pure returns (uint256) { return v ^ 81; }
    function n82(uint256 v) public pure returns (uint256) { return v ^ 82; }
    function n83(uint256 v) public pure returns (uint256) { return v ^ 83; }
    function n84(uint256 v) public pure returns (uint256) { return v ^ 84; }
    function n85(uint256 v) public pure returns (uint256) { return v ^ 85; }
    function n86(uint256 v) public pure returns (uint256) { return v ^ 86; }
    function n87(uint256 v) public pure returns (uint256) { return v ^ 87; }
    function n88(uint256 v) public pure returns (uint256) { return v ^ 88; }
    function n89(uint256 v) public pure returns (uint256) { return v ^ 89; }
    function n90(uint256 v) public pure returns (uint256) { return v ^ 90; }
    function n91(uint256 v) public pure returns (uint256) { return v ^ 91; }
    function n92(uint256 v) public pure returns (uint256) { return v ^ 92; }
    function n93(uint256 v) public pure returns (uint256) { return v ^ 93; }
    function n94(uint256 v) public pure returns (uint256) { return v ^ 94; }
    function n95(uint256 v) public pure returns (uint256) { return v ^ 95; }
    function n96(uint256 v) public pure returns (uint256) { return v ^ 96; }
}
