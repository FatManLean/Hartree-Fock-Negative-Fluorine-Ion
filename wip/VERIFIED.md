# H3 files checked with the real library (no proofs skipped)

Date: December 30, 2026 (last file finished before 10:44 AM ET). Lean 4.33.1, official release binary. Every Mathlib module the files use was built from source
(about 3,590 modules, `mathlib` version of `lean-toolchain`/`lakefile.toml` here), then every file below in this order. No errors, no `sorry`.

The line `import Mathlib` was replaced by the list of modules in `HFM.lean`, so that the rest of Mathlib did not have to be built.

| file | sha256 (first 16) | axioms used |
|---|---|---|
| X_A | a62f6d255c439bc2 | Classical.choice, Quot.sound, propext |
| Y_A | 31eb184c90d82e8a | Classical.choice, Quot.sound, propext |
| Y_H | 85d06f98082645be | Classical.choice, Quot.sound, propext |
| X_B | 329e8752030cdf70 | Classical.choice, Quot.sound, propext |
| X_C | 041241eeb7370ab4 | Classical.choice, Quot.sound, propext |
| Y_B | 5f140c725836fb69 | Classical.choice, Quot.sound, propext |
| Y_F | 24155361c381a16d | Classical.choice, Quot.sound, propext |
| Z_A | d0f45c35bbd2a667 | Classical.choice, Quot.sound, propext |
| X_D | 766b287aa174fb36 | Classical.choice, Quot.sound, propext |
| Y_C | 90bea835e20a95fa | Classical.choice, Quot.sound, propext |
| Z_C | b3a1c68e75e4d7d1 | Classical.choice, Quot.sound, propext |
| Z_D | 3faf162d96517eff | Classical.choice, Quot.sound, propext |
| X_E | 385b2808e2adf8fe | Classical.choice, Quot.sound, propext |
| Y_D | dd831b86bddf9873 | Classical.choice, Quot.sound, propext |
| Z_E | a3fff6e2d9c56fe2 | Classical.choice, Quot.sound, propext |
| X_F | 9afa58fdf602b00f | Classical.choice, Quot.sound, propext |
| Z_F | a92c98ec501e49dd | Classical.choice, Quot.sound, propext |
| X_G | 554d32a44e99be49 | Classical.choice, Quot.sound, propext |
| Z_G | e5b98e90e7334c07 | Classical.choice, Quot.sound, propext |
| Y_E | 931aa1d59ec94990 | Classical.choice, Quot.sound, propext |
| Z_K | 904140717a44759b | Classical.choice, Quot.sound, propext |
| Y_G | df492652985b8bd8 | Classical.choice, Quot.sound, propext |
| Z_I | 10eb40f551ca54ae | Classical.choice, Quot.sound, propext |
| Z_L | 7fd41176b80f5f73 | Classical.choice, Quot.sound, propext |
| Z_B | 7eb7979ea293bfc5 | Classical.choice, Quot.sound, propext |
| Z_H | a20abc789f052065 | Classical.choice, Quot.sound, propext |
| Z_J | 66980ef2ec54ce79 | Classical.choice, Quot.sound, propext |
| Z_M | 18c5494f75a86621 | Classical.choice, Quot.sound, propext |
| Z_N | 81e5982cd2d2761a | Classical.choice, Quot.sound, propext |
| Z_O | 755f56236bbdc738 | Classical.choice, Quot.sound, propext |
| Z_P | f0582d11824e3711 | Classical.choice, Quot.sound, propext |
| Z_Q | 0d56a239011043aa | Classical.choice, Quot.sound, propext |
| Z_R | 3639f89c4d336d3e | Classical.choice, Quot.sound, propext |
| Z_S | 95585e29174ddffc | Classical.choice, Quot.sound, propext |
| Z_T | a9e71143b69b3df8 | Classical.choice, Quot.sound, propext |
| Z_U | 5a7ee8e7a3f99d79 | Classical.choice, Quot.sound, propext |
| Z_V | 5bafcafbe4ce905b | Classical.choice, Quot.sound, propext |
| Z_W | 6025e8c8cd2535e6 | Classical.choice, Quot.sound, propext |
| Z_X | 048b0aa76ae191d7 | Classical.choice, Quot.sound, propext |
| Z_Y | 3b11eefa085c98c4 | Classical.choice, Quot.sound, propext |
| Z_Z | 5ebd9046cf71b32c | Classical.choice, Quot.sound, propext |
| V_A | fac58a6fedbcd656 | Classical.choice, Quot.sound, propext |
| V_B | a6d31739b0b6dc26 | Classical.choice, Quot.sound, propext |
| V_C | aec3d8c4e6c4acac | Classical.choice, Quot.sound, propext |
| V_D | 61e6d0cfbec27997 | Classical.choice, Quot.sound, propext |
| V_E | 65f2c3d8c768f1c4 | Classical.choice, Quot.sound, propext |
| V_F | dea3026e306b1f30 | Classical.choice, Quot.sound, propext |
| V_G | 5d6d22edacd1f568 | Classical.choice, Quot.sound, propext |
| V_H | 7ca477abb08d6b4f | Classical.choice, Quot.sound, propext |
| V_I | e9ff5c8aaa961621 | Classical.choice, Quot.sound, propext |
| V_J | a3e769feec3bad9a | Classical.choice, Quot.sound, propext |
| V_K | 45d5e5c39f4251df | Classical.choice, Quot.sound, propext |
| V_L | 44c622e41118e1ab | Classical.choice, Quot.sound, propext |
| V_M | 6b3a718bc45f1ecf | Classical.choice, Quot.sound, propext |
| V_N | 697f3be7fc72693f | Classical.choice, Quot.sound, propext |
| V_O | bd118ed9a246ebc8 | Classical.choice, Quot.sound, propext |
| V_P | c75dfa8825455175 | Classical.choice, Quot.sound, propext |
| V_Q | 61f851450ca91210 | Classical.choice, Quot.sound, propext |
| V_R | 9c11ef7e20c764a1 | Classical.choice, Quot.sound, propext |
| V_S | 6b4f249be728c106 | Classical.choice, Quot.sound, propext |
| V_T | 6d474429b97aebdb | Classical.choice, Quot.sound, propext |
| V_U | 73b7df4d688b532a | Classical.choice, Quot.sound, propext |
| W_A | bda2788adfd47ec9 | Quot.sound, propext |
| W_B | baf1633e535debe1 | Classical.choice, Quot.sound, propext |
| W_C | 45b1415392bf6aa5 | Classical.choice, Quot.sound, propext |
| W_D | 70852521dd63d15f | Classical.choice, Quot.sound, propext |
| W_E | fa6aa33bd836ee93 | not printed |
| W_F | 8ea5159e897e947c | Classical.choice, Quot.sound, propext |
| W_G | 81f4a54466847178 | Classical.choice, Quot.sound, propext |
| W_H | fdbd0987f074a61f | Classical.choice, Quot.sound, propext |
| W_I | 6ee3885f511e95c7 | Classical.choice, Quot.sound, propext |
| W_J | 42adccd753e49d5a | Classical.choice, Quot.sound, propext |
| W_K | e26d93df1d3c4587 | Classical.choice, Quot.sound, propext |
| W_L | 61e15609e3e15e0e | not printed |
| W_M | f36dbfdd98598228 | Classical.choice, Quot.sound, propext |
| W_N | 741323cb68a105bf | Classical.choice, Quot.sound, propext |
| W_O | ac2118705dda2c78 | Classical.choice, Quot.sound, propext |
| W_P | 6db287853c0c3deb | Classical.choice, Quot.sound, propext |
| W_Q | 8290b12314386e17 | Classical.choice, Quot.sound, propext |
| W_R | 20851c5afab82441 | Classical.choice, Quot.sound, propext |
| W_S | c45de83bc4d881a0 | Classical.choice, Quot.sound, propext |
| W_T | e12e52318ebb34b3 | Classical.choice, Quot.sound, propext |
| U_A | 2cc3a663804d1b71 | Classical.choice, Quot.sound, propext |
| U_B | f8bd9dcb2e92d735 | not printed |
| U_C | 59d99247efc34644 | Classical.choice, Quot.sound, propext |
| U_D | afe4a59573a378a8 | Classical.choice, Quot.sound, propext |
| U_E | e7a39739484043b1 | Classical.choice, Quot.sound, propext |
| U_F | 99f40a727efda1f3 | Classical.choice, Quot.sound, propext |
| U_G | b12f00f336cf289b | Classical.choice, Quot.sound, propext |
| U_H | 0456e5d050e19dc6 | Classical.choice, Quot.sound, propext |
| U_I | ff49b5c2b91a9ebf | Classical.choice, Quot.sound, propext |
| U_J | 84154fe2fb5a2290 | Classical.choice, Quot.sound, propext |
| U_K | cc3b68f8bdfe402f | Classical.choice, Quot.sound, propext |
| U_L | 98b5d04bbcd73e83 | Classical.choice, Quot.sound, propext |
| U_M | 553fb4ea030feb50 | Classical.choice, Quot.sound, propext |
| U_N | 5094ee7a2d2de98b | Classical.choice, Quot.sound, propext |
| U_O | 6d4675ea7d557a16 | Classical.choice, Quot.sound, propext |
| U_P | a1f2d3d9d131e5fd | Classical.choice, Quot.sound, propext |
| U_Q | 4d1a97dba96bdbd5 | Classical.choice, Quot.sound, propext |
| U_R | abc7e72e756253b7 | Classical.choice, Quot.sound, propext |
| U_S | d4e142f26143c524 | Classical.choice, Quot.sound, propext |
| T_A | 6f944edb885235d4 | Classical.choice, Quot.sound, propext |
| T_B | 67b7272ddde79152 | Classical.choice, Quot.sound, propext |
| T_C | 16b8fad21a25ca0b | Classical.choice, Quot.sound, propext |
| T_D | 07a41c4d935636b2 | Classical.choice, Quot.sound, propext |
| T_E | c0faaf81955c2e9c | Classical.choice, Quot.sound, propext |
| T_F | e36b03a39ce78182 | Classical.choice, Quot.sound, propext |
| T_G | 61babb7ed5a0c574 | Classical.choice, Quot.sound, propext |
| T_H | 9e4b53c0470ee09e | Classical.choice, Quot.sound, propext |
| T_I | f87710031e760d1c | Classical.choice, Quot.sound, propext |
| T_J | fbea8c290ea22b96 | Classical.choice, Quot.sound, propext |
| T_K | 9f828e382b495627 | Classical.choice, Quot.sound, propext |
| T_L | 2b806e39e7083731 | Classical.choice, Quot.sound, propext |
| T_M | 577fc1c070f49157 | Classical.choice, Quot.sound, propext |
| T_N | 5784d2bb4ba4cc76 | Classical.choice, Quot.sound, propext |
| T_O | 74224633191b9e3c | Classical.choice, Quot.sound, propext |
| T_P | 199e0f6d92c3828b | Classical.choice, Quot.sound, propext |
| T_Q | ab6425b578ee99b7 | Classical.choice, Quot.sound, propext |
| T_R | f13a2066ac175a48 | Classical.choice, Quot.sound, propext |
| T_S | 16e27462bd4eec7e | Classical.choice, Quot.sound, propext |
| T_T | 2fd3006c0630ca23 | Classical.choice, Quot.sound, propext |
| T_U | e0fa28a0ae95e46d | Classical.choice, Quot.sound, propext |
| T_V | e7adc45ac6974c12 | Classical.choice, Quot.sound, propext |
| T_W | 75c0963e8c4c70d4 | Classical.choice, Quot.sound, propext |
| T_X | d2c7bb40dc00305a | Classical.choice, Quot.sound, propext |
| T_Y | df4cccd6b6ab3cf4 | Classical.choice, Quot.sound, propext |
| T_Z | c116bac028417090 | Classical.choice, Quot.sound, propext |
| S_A | 3c625bc8ec2cdc47 | Classical.choice, Quot.sound, propext |
| S_B | 8c92462fa587b9f0 | Classical.choice, Quot.sound, propext |
