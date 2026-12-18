// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// One state, `s == 2` with `t == 0`, reached two ways: `c(x)` then `d()` in two calls,
/// and `a()`, `e()`, `f()` in three. `g()` then `h()` make `s == 4` from it.
contract SeenAtDepth {
    uint256 public s;
    uint256 public t;

    function a() external {
        if (s == 0) s = 1;
    }

    function e() external {
        if (s == 1) s = 11;
    }

    function f() external {
        if (s == 11) s = 2;
    }

    function c(uint256 x) external {
        if (s == 0) {
            s = 10;
            t = x;
        }
    }

    function d() external {
        if (s == 10) {
            s = 2;
            t = 0;
        }
    }

    function g() external {
        if (s == 2) s = 3;
    }

    function h() external {
        if (s == 3) s = 4;
    }
}

/// FAIL at depth 4, by `c`, `d`, `g`, `h` only: through `a`, `e`, `f` the state comes a
/// call too late. With `--concrete-first` the concrete route is extended first, so the
/// state is kept at depth 3 before `c`, `d` reach it at depth 2; that later arrival must
/// still be searched to the full depth.
/// @custom:halmos --invariant-depth 4
contract SeenAtDepthTest {
    SeenAtDepth internal target;

    function setUp() public {
        target = new SeenAtDepth();
    }

    function invariant_neverFour() public view {
        assert(target.s() != 4);
    }
}
