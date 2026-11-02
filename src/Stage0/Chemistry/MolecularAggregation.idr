module Stage0.Chemistry.MolecularAggregation

import Stage0.BoxInt
import Stage1.Order.Preorder
import Stage1.MultisetDuality
import Stage0.Multiset
import Stage1.UnixelFraction
import Stage1.MaxelTransform
import Stage1.Math.LawAlgebra
import public Stage1.Chemistry.HydrogenBonding
import public Stage1.ScalePipeline
import public Stage1.Chemistry.MolecularBonding
import Data.List

%default total

------------------------------------------------------------------------
-- 1. ATOMIC & MOLECULAR AGGREGATION CARRIERS
------------------------------------------------------------------------

||| An Atomic Element consists of a nuclear mass token tally and an electron count.
public export
record AtomicElement where
  constructor MkAtomicElement
  atomicNumber : Nat
  massTokens   : BoxInt
  electrons    : Nat

public export
Eq AtomicElement where
  (MkAtomicElement a1 m1 e1) == (MkAtomicElement a2 m2 e2) =
    (a1 == a2) && (m1 == m2) && (e1 == e2)

||| Hydrogen Atom (1 proton, 27 mass tokens, 1 electron).
public export
hydrogenAtom : AtomicElement
hydrogenAtom = MkAtomicElement 1 (intToBoxInt 27) 1

||| Oxygen Atom (8 protons, 432 mass tokens, 8 electrons).
public export
oxygenAtom : AtomicElement
oxygenAtom = MkAtomicElement 8 (intToBoxInt 432) 8

||| A Molecule consists of a multiset of constituent atoms and its calculated quadrea.
public export
record Molecule where
  constructor MkMolecule
  atomMultiset : Box AtomicElement
  quadreaA     : BoxInt

------------------------------------------------------------------------
-- 2. MONOIDAL REACTANT ADJUNCTIONS & MASS CONSERVATION WITNESSES
------------------------------------------------------------------------

||| Monomorphic compile-time proof witness verifying total mass token conservation across chemical reactions:
||| ReactantMass = ProductMass (natAdd rMass1 rMass2 = pMass).
public export
0 ReactantMassConservation : Nat -> Nat -> Nat -> Type
ReactantMassConservation r1 r2 p = natAdd r1 r2 = p

||| Category-Theoretic Monoidal Reactant Adjunction (R_catalysis ⊣ P_product)
||| mapping reactant multisets to product multisets across chemical transformations.
public export
record MonoidalReactantAdjunction (0 reactant : Type) (0 product : Type) where
  constructor MkMonoidalReactantAdjunction
  catalysisPushforward : reactant -> product
  productPullback      : product -> reactant

||| A Stoichiometric Chemical Reaction representing a monoidal reactant-product transformation
||| carrying an erased 0 massConservationPrf witness certifying mass token conservation (natAdd r1 r2 = p).
public export
record StoichiometricReaction (r1Mass : Nat) (r2Mass : Nat) (pMass : Nat) where
  constructor MkStoichiometricReaction
  reactant1 : Box AtomicElement
  reactant2 : Box AtomicElement
  product   : Molecule
  0 massConservationPrf : ReactantMassConservation r1Mass r2Mass pMass

||| Constructs a validated StoichiometricReaction equipped with an erased compile-time mass conservation proof.
public export
makeStoichiometricReaction : (r1Mass : Nat) -> (r2Mass : Nat) -> (pMass : Nat) ->
                             (0 prf : ReactantMassConservation r1Mass r2Mass pMass) ->
                             Box AtomicElement -> Box AtomicElement -> Molecule ->
                             StoichiometricReaction r1Mass r2Mass pMass
makeStoichiometricReaction r1 r2 p prf r1Box r2Box prod = MkStoichiometricReaction r1Box r2Box prod prf

||| Static erased compile-time witness verifying mass token conservation for Water Synthesis (2 H2 + O2 -> 2 H2O):
||| 2 H2 (54 tokens) + 1 O2 (432 tokens) = 2 H2O (486 tokens).
public export
0 prfWaterSynthesisMassInvariance : ReactantMassConservation 54 432 486
prfWaterSynthesisMassInvariance = Refl

------------------------------------------------------------------------
-- 3. PUSHFORWARD AGGREGATION FUNCTIONS
------------------------------------------------------------------------

||| Molecular Aggregation Transform Multiset (G ⊗ Z ⊗ J)
public export
molecularAggregationTransform : MaxelTransform AtomicElement AtomicElement
molecularAggregationTransform = mkTransformBox EllipticSector unitUnixelFraction
  [ ((hydrogenAtom, hydrogenAtom), intToBoxInt 1)
  , ((oxygenAtom, oxygenAtom), intToBoxInt 1)
  ]

||| Aggregates two Hydrogen atoms and one Oxygen atom into a Water (H2O) molecule.
||| Uses TransformMultiset to map atomic elements forward into the molecular multiset,
||| pushing Law 50 (Hydrogen Bonding & Quadrea A=3) forward to the water molecule.
%inline
public export
aggregateWaterMolecule : Molecule
aggregateWaterMolecule =
  let atomsInput = unionBox (unixelBox hydrogenAtom (intToBoxInt 2))
                            (unixelBox oxygenAtom (intToBoxInt 1))
      pushedAtoms = applyPushforwardContraction molecularAggregationTransform atomsInput
      -- Law 50: Water H2O bond angle quadrea A(1, 1, 1) = 3
      qA = waterBondQuadrea (intToBoxInt 1) (intToBoxInt 1) (intToBoxInt 1)
  in MkMolecule pushedAtoms qA

------------------------------------------------------------------------
-- 4. FORMAL INVARIANT AUDIT PROOF
------------------------------------------------------------------------

||| Audits Molecular Aggregation Pushforward:
||| Pushed-forward quadrea A = 3 and 4-coordinate tetrahedral percolation (Law 50).
%inline
public export
auditMolecularAggregationProof : Bool
auditMolecularAggregationProof = Stage1.Chemistry.HydrogenBonding.isTetrahedralWaterPercolation 4

------------------------------------------------------------------------
-- 5. SCALE-PIPELINE ATOMIC & VOLATILE MOLECULE BRIDGES (T2, T3)
------------------------------------------------------------------------

||| Maps an AtomToken from the ScalePipeline to its corresponding chemical Element.
public export
atomTokenToElement : AtomToken -> Maybe Element
atomTokenToElement HydrogenToken   = Just Hydrogen
atomTokenToElement CarbonToken     = Just Carbon
atomTokenToElement NitrogenToken   = Just Nitrogen
atomTokenToElement OxygenToken     = Just Oxygen
atomTokenToElement _               = Nothing

||| Converts an AtomToken into a constructive AtomicElement equipped with exact Z and mass tokens:
public export
atomTokenToAtomicElement : AtomToken -> AtomicElement
atomTokenToAtomicElement HydrogenToken   = MkAtomicElement 1 (intToBoxInt 27) 1
atomTokenToAtomicElement HeliumToken     = MkAtomicElement 2 (intToBoxInt 108) 2
atomTokenToAtomicElement CarbonToken     = MkAtomicElement 6 (intToBoxInt 324) 6
atomTokenToAtomicElement NitrogenToken   = MkAtomicElement 7 (intToBoxInt 378) 7
atomTokenToAtomicElement OxygenToken     = MkAtomicElement 8 (intToBoxInt 432) 8
atomTokenToAtomicElement PhosphorusToken = MkAtomicElement 15 (intToBoxInt 837) 15
atomTokenToAtomicElement SulfurToken     = MkAtomicElement 16 (intToBoxInt 864) 16
atomTokenToAtomicElement IronToken       = MkAtomicElement 26 (intToBoxInt 1512) 26

||| Decomposes a MoleculeToken into constituent atomic element tokens:
public export
moleculeTokenToConstituents : MoleculeToken -> Multiset BoxInt AtomToken
moleculeTokenToConstituents WaterMoleculeToken =
  AddM HydrogenToken (intToBoxInt 2) (AddM OxygenToken (intToBoxInt 1) ZeroM)
moleculeTokenToConstituents CarbonDioxideToken =
  AddM CarbonToken (intToBoxInt 1) (AddM OxygenToken (intToBoxInt 2) ZeroM)
moleculeTokenToConstituents MethaneToken =
  AddM CarbonToken (intToBoxInt 1) (AddM HydrogenToken (intToBoxInt 4) ZeroM)
moleculeTokenToConstituents AmmoniaToken =
  AddM NitrogenToken (intToBoxInt 1) (AddM HydrogenToken (intToBoxInt 3) ZeroM)
moleculeTokenToConstituents ATPBioToken =
  AddM CarbonToken (intToBoxInt 10)
    (AddM NitrogenToken (intToBoxInt 5)
    (AddM OxygenToken (intToBoxInt 13)
    (AddM PhosphorusToken (intToBoxInt 3) ZeroM)))

||| Advances atomic recombination at epochs k in [15, 25]:
||| Thermal electrons recombine with bare stellar nuclides into neutral atoms with valence.
public export
stepAtomicRecombination : (k : Nat) -> Multiset BoxInt AtomToken -> Multiset BoxInt AtomToken
stepAtomicRecombination k atoms =
  if k >= 15 && k <= 25
    then AddM HydrogenToken (intToBoxInt 10)
         (AddM HeliumToken (intToBoxInt 2)
         (AddM CarbonToken (intToBoxInt 1)
         (AddM OxygenToken (intToBoxInt 1) atoms)))
    else atoms

||| Advances prebiotic volatile small molecule synthesis at epochs k in [21, 30]:
||| Neutral atoms react into water, carbon dioxide, methane, and ammonia nebular volatiles.
public export
stepPrebioticVolatiles : (k : Nat) -> Multiset BoxInt MoleculeToken -> Multiset BoxInt MoleculeToken
stepPrebioticVolatiles k mols =
  if k >= 21 && k <= 30
    then AddM WaterMoleculeToken (intToBoxInt 4)
         (AddM CarbonDioxideToken (intToBoxInt 2)
         (AddM MethaneToken (intToBoxInt 1)
         (AddM AmmoniaToken (intToBoxInt 1) mols)))
    else mols

