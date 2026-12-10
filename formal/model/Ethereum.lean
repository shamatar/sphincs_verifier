import Scheme.Spec

namespace EthereumModel

open leanSphincs OracleComp OracleSpec

/-- Interpret the forward permutation queries made by the reference verifier with
Keccak-f[1600], using the interpreter of the pinned Ethereum known-answer tests. -/
def keccak : QueryImpl Model.RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

def verify (key message signature : Spec.Bytes) : Bool :=
  Id.run (simulateQ keccak (Spec.verify key message signature))

end EthereumModel
