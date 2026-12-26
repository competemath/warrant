(* Fingerprints of the official definitions the kernel has shortcuts for.
   Regenerate with tools/gen_prims/gen_prims.exe over official Init exports and corpus files. *)

let table : (string * string list) list =
  [
    ("Nat", [ "7dd3ae433f278ebd32cd53d472f70976bd0e2ebba418f01ddb43751c8a5c5bf5" ]);
    ("Bool", [ "d474ecc4f23f1064b2fb8a6faf0c0715541774ee8b16b611a45887ca205af340" ]);
    ( "Nat.add",
      [
        "2cd920134a14790575b280b08df18327af5ffef500224719a4ca8b479e69f66e";
        "d4cba1444cd61fdbd3b3b262da31d1c52469b5b4647a29e5bf9c5f21b7427b70";
      ] );
    ( "Nat.sub",
      [
        "0273c8aba0f7b9c61decf73569e75ab59cecdcf1f1063f4ccf4f5a713c6cc6fe";
        "98e9e73342610dd2694f5af2fad287eb59e7004658513ff29c37b82629d8044a";
      ] );
    ( "Nat.mul",
      [
        "6886d3a9013fbe8144c61f8dbea7d31e38ba9bbc8df24a8e97e397e69374967a";
        "c6740e8d91ff0a554c557982a0897dc785572a9dcaeabdd37087a712584e5f3c";
      ] );
    ( "Nat.div",
      [
        "1b4058ac1920492e284ea9bc47eb9228c28b84badc1b33d12d2ad338542acc5c";
        "2c104125938e3f73b1507d28810d17bb6a9731c2e5b084f833c90aeb444d43c1";
      ] );
    ( "Nat.mod",
      [
        "5779d2ca7e85ef67a2c1436d040ff910a075bdb1f365e07fbccb761be586044c";
        "aa52c45849df2b1617108e2aec72180e1b62430cadf705029e04dece1c9679b3";
      ] );
    ( "Nat.gcd",
      [
        "25a04f00019931225e0d75a06d411ee222af5a0fa5e59874e62245a7542565de";
        "49d4a8eada64901fe90790a6f1b999e350a380eabec8083d804e2d22d902807e";
      ] );
    ( "Nat.beq",
      [
        "35e2ef9051434370be9d33303f255e4010630e093efb109ec469681359ffdf44";
        "cb3b839a0d1fe05b68c2c9ee99a11f4c2a0b79641f3cb212112a1f1d241f0f0c";
      ] );
    ( "Nat.ble",
      [
        "2cb8084b25d29f78fbbd7496eb8c24a0dd5547c839160273541d12e9e29557aa";
        "a13e786331c9c47e153cb8f3da0092c6bb63a895f2d1c73bfed8a6637bcfbe5e";
      ] );
    ( "Nat.land",
      [
        "966cd195ca2f5c4c0b9fc62a91f34ce8288b97e5e95a2ca8836ead98a9872393";
        "da34ef1eefe0b53125f939f479108607aaf5c96ba0306f0f835b63b7b394bdf7";
      ] );
    ( "Nat.lor",
      [
        "5358304e70000ab6da61b754e6b46690753bc0ed180e275b3ef67ec09dd53e8e";
        "8ea35b0042befa4798078a64bcc281e2ca2fcfa7727f5249d805a0df76090a6e";
      ] );
    ( "Nat.xor",
      [
        "0ffeb1dfa617faa2b194abe46ca8ef5154d3cbc05d808d53a52f4e9ac1d80bad";
        "293b8ee2737b3c9852a2e1daed086af8de3f612739179d420f74e04fe3434092";
      ] );
    ( "Nat.shiftLeft",
      [
        "dc14348304b0a4da5c57531c1984001697c724d957c0e30e494a776cfd0e4767";
        "e2e710d1ecb22f1fbbb755cb6f9a92c5b32f2d52dc2c729a61c27675cad3a777";
      ] );
    ( "Nat.shiftRight",
      [
        "06c7be6f7b1a83e62d2118b66f3b9045a1461fc1e73b81e789292b40e53fa287";
        "187d6c1f7d3dc9efeed01e4d0a2e4603e90526ecb5fba856c38711443a5d371b";
      ] );
    ( "Nat.pow",
      [
        "18878b5b0f67bc5876e459484ce2d7eef69863c3b6c9c2c6e37698d3be4e48f6";
        "a6a7ace2b78d1624bc2153d6b5e828a2bd10c58f293ca8cc38faa2e09c55e811";
      ] );
    ( "Nat.log2",
      [
        "719c591b1c172b3e7d101d2bfa07cd4d890a1aa9719e007e093f084e806f5af6";
        "d7bd6c0a9bf1784610dd5cc63c3a9a62f911d47c921b7f2aaa006f33dd0d21a3";
      ] );
    ( "String",
      [
        "57645e46892653c91b534cf72b1e7281aa0a51ba93d5415a9596b2bf24180261";
        "cdc12fb0d53b717c0b293c8e624dec4a42b8187f53f4cde56c7946e2e492a32d";
      ] );
    ( "ByteArray",
      [
        "4e783b85e8c6b2c10cd8e282947da5b075db1a82f753b1e0290ce93e6dc4c7cf";
        "d11042036d33ddd95dda248851d03899a6143126b2b6ec94416398eef670bb6d";
      ] );
    ( "UInt8.ofNat",
      [
        "305bbe78ddec7bc9c11ff5d9c09b994b60f5fca4a2dc352dbce2a58ec200ade2";
        "76c015fb39a636f80a091bb3477220df79fb8d70e652dcc0c26a5601b2b81ed4";
      ] );
    ( "ByteArray.size",
      [
        "4fb47dea74c10b58e7012650e382f66fa54317fa84c46c8da9504bce7f3a99c9";
        "96115e8303efc7130dbcf87f7ca502017fa4f3b59ab0a75c69de5bd03ad18cf0";
      ] );
    ("ByteArray.getAsNat!", [ "3806839f986f06c5c7558a87ab96d9991b4fbd56b9a5326e2e7d8eeb35adaac6" ]);
  ]
