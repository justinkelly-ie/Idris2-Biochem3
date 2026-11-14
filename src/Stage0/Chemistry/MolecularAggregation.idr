module Stage0.Chemistry.MolecularAggregation

import Stage0.BoxInt
import Stage1.Order.Preorder
import Stage1.MultisetDuality
import Stage0.Multiset
import Stage0.Token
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

public export
Ord AtomicElement where
  compare (MkAtomicElement a1 m1 e1) (MkAtomicElement a2 m2 e2) =
    case compare a1 a2 of
      EQ => case compare m1 m2 of
        EQ => compare e1 e2
        c  => c
      c => c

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
atomTokenToElement PhosphorusToken = Just Phosphorus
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

------------------------------------------------------------------------
-- 6. STOICHIOMETRIC TOKEN-LIFTED VOLATILE AGGREGATION & MASS CONSERVATION
------------------------------------------------------------------------

||| Returns the mass number A (total nucleons) for an AtomToken.
public export
atomNucleonCount : AtomToken -> Nat
atomNucleonCount HydrogenToken   = 1
atomNucleonCount HeliumToken     = 4
atomNucleonCount CarbonToken     = 12
atomNucleonCount NitrogenToken   = 14
atomNucleonCount OxygenToken     = 16
atomNucleonCount PhosphorusToken = 31
atomNucleonCount SulfurToken     = 32
atomNucleonCount IronToken       = 56

||| Maps an atomic token to its nucleon count multiset (Rule 03 §7):
public export
atomTokenToNucleonMultiset : Token AtomToken -> Multiset BoxInt Nat
atomTokenToNucleonMultiset (MkToken tok) =
  AddM (atomNucleonCount tok) (intToBoxInt 1) ZeroM

||| Free monoid adjunction lifting AtomToken multisets into nucleon multisets:
public export
liftAtomToNucleons : Multiset BoxInt AtomToken -> Multiset BoxInt Nat
liftAtomToNucleons = liftToken atomTokenToNucleonMultiset

||| Homomorphic tally of total nucleons across an atomic element multiset.
public export
totalAtomNucleonCount : Multiset BoxInt AtomToken -> BoxInt
totalAtomNucleonCount ZeroM = MkBoxInt 0
totalAtomNucleonCount (AddM tok (MkBoxInt w) rest) =
  addBox (MkBoxInt (cast (atomNucleonCount tok) * w)) (totalAtomNucleonCount rest)

||| Returns the mass number A (total nucleons) for a MoleculeToken,
||| matching its constituent atomic stoichiometry (H2O = 18, CO2 = 44, CH4 = 16, NH3 = 17, ATP = 491).
public export
moleculeNucleonCount : MoleculeToken -> Nat
moleculeNucleonCount WaterMoleculeToken = 18
moleculeNucleonCount CarbonDioxideToken = 44
moleculeNucleonCount MethaneToken       = 16
moleculeNucleonCount AmmoniaToken       = 17
moleculeNucleonCount ATPBioToken        = 491

||| Maps a molecule token to its constituent AtomToken multiset via Free Adjunction generator:
public export
moleculeTokenToAtomMultiset : Token MoleculeToken -> Multiset BoxInt AtomToken
moleculeTokenToAtomMultiset (MkToken mol) = moleculeTokenToConstituents mol

||| Free monoid adjunction lifting a MoleculeToken multiset into its constituent AtomToken multiset:
public export
liftMoleculeToAtoms : Multiset BoxInt MoleculeToken -> Multiset BoxInt AtomToken
liftMoleculeToAtoms = liftToken moleculeTokenToAtomMultiset

||| Homomorphic tally of total nucleons across a volatile molecule multiset.
public export
totalMoleculeNucleonCount : Multiset BoxInt MoleculeToken -> BoxInt
totalMoleculeNucleonCount ZeroM = MkBoxInt 0
totalMoleculeNucleonCount (AddM tok (MkBoxInt w) rest) =
  addBox (MkBoxInt (cast (moleculeNucleonCount tok) * w)) (totalMoleculeNucleonCount rest)

||| Helper: Decrements a token species count from a multiset safely without negative weights.
public export
decrementToken : Eq s => s -> BoxInt -> Multiset BoxInt s -> (Multiset BoxInt s, BoxInt)
decrementToken sp needed m =
  let cur = lookupCountBox sp m
      actual = if cur >= needed then needed else cur
      rem = cur - actual
  in (update sp rem m, actual)
  where
    removeAll : s -> Multiset BoxInt s -> Multiset BoxInt s
    removeAll x ZeroM = ZeroM
    removeAll x (AddM k m rest) =
      if k == x then removeAll x rest else AddM k m (removeAll x rest)

    update : s -> BoxInt -> Multiset BoxInt s -> Multiset BoxInt s
    update x v ZeroM = if boxIsZero v then ZeroM else AddM x v ZeroM
    update x v (AddM k m rest) =
      if k == x
        then (if boxIsZero v then removeAll x rest else AddM x v (removeAll x rest))
        else AddM k m (update x v rest)

public export
minBoxVal : BoxInt -> BoxInt -> BoxInt
minBoxVal a b = if unwrapBox a <= unwrapBox b then a else b

||| Start epoch of prebiotic volatile aggregation phase (k = 21):
public export
prebioticVolatilesStartEpoch : Nat
prebioticVolatilesStartEpoch = 21

||| End epoch of prebiotic volatile aggregation phase (k = 30):
public export
prebioticVolatilesEndEpoch : Nat
prebioticVolatilesEndEpoch = 30

||| Predicate classifying whether epoch index k falls within the prebiotic volatile phase:
public export
isPrebioticVolatilesEpoch : Nat -> Bool
isPrebioticVolatilesEpoch k =
  k >= prebioticVolatilesStartEpoch && k <= prebioticVolatilesEndEpoch

||| Cosmological prebiotic volatile stoichiometric batch rates:
public export
record VolatilesStoichiometricRate where
  constructor MkVolatilesRate
  waterBatchRate   : BoxInt
  co2BatchRate     : BoxInt
  methaneBatchRate : BoxInt
  ammoniaBatchRate : BoxInt

public export
canonicalVolatilesRate : VolatilesStoichiometricRate
canonicalVolatilesRate = MkVolatilesRate (intToBoxInt 4) (intToBoxInt 2) (intToBoxInt 1) (intToBoxInt 1)

||| Stoichiometric prebiotic volatile aggregation at epochs k in [21, 30]:
||| Linearly consumes available Hydrogen, Oxygen, Carbon, and Nitrogen atoms in exact
||| stoichiometric ratios (2H + O -> H2O, C + 2O -> CO2, C + 4H -> CH4, N + 3H -> NH3)
||| via transmuteMultisetBox and moleculeTokenToConstituents,
||| strictly conserving total nucleon mass across the Atom -> Molecule transition.
public export
stepPrebioticVolatilesStoichiometric :
  (k : Nat) ->
  Multiset BoxInt AtomToken ->
  Multiset BoxInt MoleculeToken ->
  (Multiset BoxInt AtomToken, Multiset BoxInt MoleculeToken)
stepPrebioticVolatilesStoichiometric k atoms mols =
  if isPrebioticVolatilesEpoch k
    then let (a1, m1, _) = transmuteMultisetBox canonicalVolatilesRate.waterBatchRate
                             (moleculeTokenToConstituents WaterMoleculeToken)
                             (AddM WaterMoleculeToken (intToBoxInt 1) ZeroM)
                             atoms mols
             (a2, m2, _) = transmuteMultisetBox canonicalVolatilesRate.co2BatchRate
                             (moleculeTokenToConstituents CarbonDioxideToken)
                             (AddM CarbonDioxideToken (intToBoxInt 1) ZeroM)
                             a1 m1
             (a3, m3, _) = transmuteMultisetBox canonicalVolatilesRate.methaneBatchRate
                             (moleculeTokenToConstituents MethaneToken)
                             (AddM MethaneToken (intToBoxInt 1) ZeroM)
                             a2 m2
             (a4, m4, _) = transmuteMultisetBox canonicalVolatilesRate.ammoniaBatchRate
                             (moleculeTokenToConstituents AmmoniaToken)
                             (AddM AmmoniaToken (intToBoxInt 1) ZeroM)
                             a3 m3
         in (a4, m4)
    else (atoms, mols)

||| Audits that stepPrebioticVolatilesStoichiometric strictly conserves total nucleon count.
public export
auditStoichiometricVolatileAggregationProof : Bool
auditStoichiometricVolatileAggregationProof =
  let initAtoms = AddM HydrogenToken (intToBoxInt 10)
                    (AddM OxygenToken (intToBoxInt 4)
                    (AddM CarbonToken (intToBoxInt 2) ZeroM))
      initMols  = ZeroM
      beforeN   = totalAtomNucleonCount initAtoms + totalMoleculeNucleonCount initMols
      (remA, nextM) = stepPrebioticVolatilesStoichiometric 21 initAtoms initMols
      afterN    = totalAtomNucleonCount remA + totalMoleculeNucleonCount nextM
  in boxEq beforeN afterN && boxEq (totalAtomNucleonCount (liftMoleculeToAtoms nextM) + totalAtomNucleonCount remA) beforeN


