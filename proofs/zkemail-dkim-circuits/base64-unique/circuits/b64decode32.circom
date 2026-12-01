pragma circom 2.1.6;
include "lib/base64.circom";
// Exactly the instantiation used by EmailVerifier: Base64Decode(32) on the 44-char bh= value.
component main = Base64Decode(32);
