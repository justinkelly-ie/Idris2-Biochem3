module Stage0.Chemistry.ReactionKinetics

import Stage0.BoxInt
import Stage0.Multiset
import Stage0.Token
import Stage1.UnixelFraction
import Stage0.OnSeq.FusedStream
import public Stage0.TransitionNetwork
import Data.Fuel
import Data.List
import Data.Vect

%default total

------------------------------------------------------------------------
-- 1. ABSTRACT SPECIES TOKENS & TRANSITION NETWORK ALIASES
------------------------------------------------------------------------

||| An abstract chemical species identifier in a discrete reaction network.
public export
data SpeciesToken = SpeciesA | SpeciesB | SpeciesC

public export
Eq SpeciesToken where
  SpeciesA == SpeciesA = True
  SpeciesB == SpeciesB = True
  SpeciesC == SpeciesC = True
  _        == _        = False

public export
Ord SpeciesToken where
  compare x y = compare (tag x) (tag y)
    where
      tag : SpeciesToken -> Nat
      tag SpeciesA = 0
      tag SpeciesB = 1
      tag SpeciesC = 2

public export
DiscreteCoord SpeciesToken where

public export
Show SpeciesToken where
  show SpeciesA = "A"
  show SpeciesB = "B"
  show SpeciesC = "C"

||| Reaction stoichiometry entry: delta change for a species count.
public export
0 StoichiometryDelta : Type
StoichiometryDelta = Stage0.TransitionNetwork.StoichiometryDelta SpeciesToken

||| Elementary chemical reaction channel R_j:
public export
0 ReactionChannel : Type
ReactionChannel = Stage0.TransitionNetwork.TransitionChannel SpeciesToken

||| Discrete chemical state: indexed carrier tally of species populations.
public export
0 ChemicalState : Type
ChemicalState = TransitionCarrier SpeciesToken

||| Deforested stream generator simulating chemical reaction trajectory over consecutive steps.
public export
streamReactionKinetics : ReactionChannel -> ChemicalState -> FusedStream ChemicalState
streamReactionKinetics = streamTransitionTrajectoryCarrier

||| Runs a fueled reaction kinetics trajectory using stream fold.
public export
runReactionTrajectory : Fuel -> ReactionChannel -> ChemicalState -> ChemicalState
runReactionTrajectory = runTransitionTrajectoryCarrier

||| Runs a reaction kinetics trajectory over Nat fuel.
public export
runReactionTrajectoryNat : Nat -> ReactionChannel -> ChemicalState -> ChemicalState
runReactionTrajectoryNat = runTransitionTrajectoryCarrierNat

------------------------------------------------------------------------
-- 2. MOLECULAR SPECIES TOKENS & CHEMICAL SYNTHESIS NETWORKS
------------------------------------------------------------------------

||| Molecular species tokens participating in stoichiometric reaction kinetics.
public export
data MolecularSpecies =
    H2        -- Hydrogen gas (H2): 2 H atoms, mass 2
  | O2        -- Oxygen gas (O2): 2 O atoms, mass 32
  | H2O       -- Water (H2O): 2 H + 1 O, mass 18
  | CO2       -- Carbon dioxide: 1 C + 2 O, mass 44
  | CH4       -- Methane: 1 C + 4 H, mass 16
  | N2        -- Nitrogen gas: 2 N atoms, mass 28
  | NH3       -- Ammonia: 1 N + 3 H, mass 17

public export
Eq MolecularSpecies where
  H2  == H2  = True
  O2  == O2  = True
  H2O == H2O = True
  CO2 == CO2 = True
  CH4 == CH4 = True
  N2  == N2  = True
  NH3 == NH3 = True
  _   == _   = False

public export
Ord MolecularSpecies where
  compare x y = compare (tag x) (tag y)
    where
      tag : MolecularSpecies -> Nat
      tag H2  = 0
      tag O2  = 1
      tag H2O = 2
      tag CO2 = 3
      tag CH4 = 4
      tag N2  = 5
      tag NH3 = 6

public export
DiscreteCoord MolecularSpecies where

public export
Show MolecularSpecies where
  show H2  = "H2"
  show O2  = "O2"
  show H2O = "H2O"
  show CO2 = "CO2"
  show CH4 = "CH4"
  show N2  = "N2"
  show NH3 = "NH3"

------------------------------------------------------------------------
-- 2b. CONSTITUENT ELEMENTAL ATOM MULTISETS & OBSERVABLE DERIVATIONS (Rule 03 §8)
------------------------------------------------------------------------

||| Elemental species:
public export
data ElementSpecies = ElemH | ElemO | ElemC | ElemN

public export
Eq ElementSpecies where
  ElemH == ElemH = True
  ElemO == ElemO = True
  ElemC == ElemC = True
  ElemN == ElemN = True
  _     == _     = False

public export
Ord ElementSpecies where
  compare x y = compare (tag x) (tag y)
    where
      tag : ElementSpecies -> Nat
      tag ElemH = 0
      tag ElemO = 1
      tag ElemC = 2
      tag ElemN = 3

public export
DiscreteCoord ElementSpecies where

public export
Show ElementSpecies where
  show ElemH = "H"
  show ElemO = "O"
  show ElemC = "C"
  show ElemN = "N"

||| Maps a molecular token to its constituent elemental atoms multiset (Rule 03 §8):
public export
moleculeToAtoms : Token MolecularSpecies -> Carrier ElementSpecies
moleculeToAtoms (MkToken H2)  = singletonCarrier ElemH (MkBoxInt 2)
moleculeToAtoms (MkToken O2)  = singletonCarrier ElemO (MkBoxInt 2)
moleculeToAtoms (MkToken H2O) = singletonCarrier ElemH (MkBoxInt 2) <+> singletonCarrier ElemO (MkBoxInt 1)
moleculeToAtoms (MkToken CO2) = singletonCarrier ElemC (MkBoxInt 1) <+> singletonCarrier ElemO (MkBoxInt 2)
moleculeToAtoms (MkToken CH4) = singletonCarrier ElemC (MkBoxInt 1) <+> singletonCarrier ElemH (MkBoxInt 4)
moleculeToAtoms (MkToken N2)  = singletonCarrier ElemN (MkBoxInt 2)
moleculeToAtoms (MkToken NH3) = singletonCarrier ElemN (MkBoxInt 1) <+> singletonCarrier ElemH (MkBoxInt 3)

||| Free monoid extension lifting molecular carriers into elemental atom carriers:
public export
liftMoleculeToAtoms : Carrier MolecularSpecies -> Carrier ElementSpecies
liftMoleculeToAtoms = liftCarrier moleculeToAtoms

||| Observes the exact count of an elemental atom in a molecule by reduction over constituent multiset tokens:
public export
atomCountInMolecule : ElementSpecies -> MolecularSpecies -> BoxInt
atomCountInMolecule elem mol =
  lookupCarrier elem (moleculeToAtoms (MkToken mol))

||| Generates atom count weight table for an elemental species directly from the
||| constituent atom multiset (Rule 03 §8), eliminating hardcoded association tables:
public export
atomWeightTableFor : ElementSpecies -> List (MolecularSpecies, BoxInt)
atomWeightTableFor elem =
  let species = [H2, O2, H2O, CO2, CH4, N2, NH3]
  in map (\sp => (sp, atomCountInMolecule elem sp)) species

||| Hydrogen atom count weight table observed from constituent atom multiset:
public export
hAtomWeightTable : List (MolecularSpecies, BoxInt)
hAtomWeightTable = atomWeightTableFor ElemH

||| Oxygen atom count weight table observed from constituent atom multiset:
public export
oAtomWeightTable : List (MolecularSpecies, BoxInt)
oAtomWeightTable = atomWeightTableFor ElemO

||| Carbon atom count weight table observed from constituent atom multiset:
public export
cAtomWeightTable : List (MolecularSpecies, BoxInt)
cAtomWeightTable = atomWeightTableFor ElemC

||| Nitrogen atom count weight table observed from constituent atom multiset:
public export
nAtomWeightTable : List (MolecularSpecies, BoxInt)
nAtomWeightTable = atomWeightTableFor ElemN

------------------------------------------------------------------------
-- 3. CANONICAL CHEMICAL REACTION CHANNELS
------------------------------------------------------------------------

||| Water Synthesis: 2 H2 + O2 -> 2 H2O
public export
waterSynthesisChannel : TransitionChannel MolecularSpecies
waterSynthesisChannel =
  MkChannel 1
    [ MkDelta H2 (intToBoxInt (-2))
    , MkDelta O2 (intToBoxInt (-1))
    , MkDelta H2O (intToBoxInt 2)
    ]
    (intToBoxInt 10)

||| Methane Combustion: CH4 + 2 O2 -> CO2 + 2 H2O
public export
methaneCombustionChannel : TransitionChannel MolecularSpecies
methaneCombustionChannel =
  MkChannel 2
    [ MkDelta CH4 (intToBoxInt (-1))
    , MkDelta O2 (intToBoxInt (-2))
    , MkDelta CO2 (intToBoxInt 1)
    , MkDelta H2O (intToBoxInt 2)
    ]
    (intToBoxInt 25)

||| Haber-Bosch Ammonia Synthesis: N2 + 3 H2 -> 2 NH3
public export
haberBoschChannel : TransitionChannel MolecularSpecies
haberBoschChannel =
  MkChannel 3
    [ MkDelta N2 (intToBoxInt (-1))
    , MkDelta H2 (intToBoxInt (-3))
    , MkDelta NH3 (intToBoxInt 2)
    ]
    (intToBoxInt 5)

------------------------------------------------------------------------
-- 3b. MULTI-TOKEN STOICHIOMETRIC REACTION TRANSITIONS (Rule 03 & 04)
------------------------------------------------------------------------

||| Water Synthesis multi-token firing: 2 H2 + O2 -> 2 H2O:
public export
fireWaterSynthesisMultiToken : TransitionCarrier MolecularSpecies -> Maybe (TransitionCarrier MolecularSpecies)
fireWaterSynthesisMultiToken =
  fireMultiTokenCarrier [toToken H2, toToken H2, toToken O2] [toToken H2O, toToken H2O]

||| Methane Combustion multi-token firing: CH4 + 2 O2 -> CO2 + 2 H2O:
public export
fireMethaneCombustionMultiToken : TransitionCarrier MolecularSpecies -> Maybe (TransitionCarrier MolecularSpecies)
fireMethaneCombustionMultiToken =
  fireMultiTokenCarrier [toToken CH4, toToken O2, toToken O2] [toToken CO2, toToken H2O, toToken H2O]

||| Haber-Bosch Ammonia Synthesis multi-token firing: N2 + 3 H2 -> 2 NH3:
public export
fireHaberBoschMultiToken : TransitionCarrier MolecularSpecies -> Maybe (TransitionCarrier MolecularSpecies)
fireHaberBoschMultiToken =
  fireMultiTokenCarrier [toToken N2, toToken H2, toToken H2, toToken H2] [toToken NH3, toToken NH3]

------------------------------------------------------------------------
-- 3c. FREE ADJUNCTION ATOMIC SPECIES HOMOMORPHISMS (Rule 03 §7)
------------------------------------------------------------------------

public export
hAtomCount : MolecularSpecies -> Nat
hAtomCount m = boxToNat (absBox (atomCountInMolecule ElemH m))

public export
oAtomCount : MolecularSpecies -> Nat
oAtomCount m = boxToNat (absBox (atomCountInMolecule ElemO m))

public export
cAtomCount : MolecularSpecies -> Nat
cAtomCount m = boxToNat (absBox (atomCountInMolecule ElemC m))

public export
nAtomCount : MolecularSpecies -> Nat
nAtomCount m = boxToNat (absBox (atomCountInMolecule ElemN m))

||| Total Hydrogen atom count tally across a molecular carrier:
public export
totalHAtoms : Carrier MolecularSpecies -> BoxInt
totalHAtoms =
  foldBoxTreeL (\acc, (m, (MkBoxInt w)) => addBox (MkBoxInt (cast (hAtomCount m) * w)) acc) (MkBoxInt 0)

||| Total Oxygen atom count tally across a molecular carrier:
public export
totalOAtoms : Carrier MolecularSpecies -> BoxInt
totalOAtoms =
  foldBoxTreeL (\acc, (m, (MkBoxInt w)) => addBox (MkBoxInt (cast (oAtomCount m) * w)) acc) (MkBoxInt 0)

||| Total Carbon atom count tally across a molecular carrier:
public export
totalCAtoms : Carrier MolecularSpecies -> BoxInt
totalCAtoms =
  foldBoxTreeL (\acc, (m, (MkBoxInt w)) => addBox (MkBoxInt (cast (cAtomCount m) * w)) acc) (MkBoxInt 0)

||| Total Nitrogen atom count tally across a molecular carrier:
public export
totalNAtoms : Carrier MolecularSpecies -> BoxInt
totalNAtoms =
  foldBoxTreeL (\acc, (m, (MkBoxInt w)) => addBox (MkBoxInt (cast (nAtomCount m) * w)) acc) (MkBoxInt 0)

------------------------------------------------------------------------
-- 4. CONSERVATION LAW AUDITS
------------------------------------------------------------------------

||| Audits that Water Synthesis preserves Hydrogen and Oxygen atom counts.
public export
auditWaterSynthesisConservation : Bool
auditWaterSynthesisConservation =
  isConservativeDelta hAtomWeightTable waterSynthesisChannel.deltas &&
  isConservativeDelta oAtomWeightTable waterSynthesisChannel.deltas

||| Audits that Methane Combustion preserves Carbon, Hydrogen, and Oxygen atom counts.
public export
auditMethaneCombustionConservation : Bool
auditMethaneCombustionConservation =
  isConservativeDelta cAtomWeightTable methaneCombustionChannel.deltas &&
  isConservativeDelta hAtomWeightTable methaneCombustionChannel.deltas &&
  isConservativeDelta oAtomWeightTable methaneCombustionChannel.deltas

||| Audits that Haber-Bosch Ammonia Synthesis preserves Nitrogen and Hydrogen atom counts.
public export
auditHaberBoschConservation : Bool
auditHaberBoschConservation =
  isConservativeDelta nAtomWeightTable haberBoschChannel.deltas &&
  isConservativeDelta hAtomWeightTable haberBoschChannel.deltas

||| Audits mass-action discrete reaction kinetics over deforested stream transducers:
||| Tests reaction A -> B with stoichiometric conservation (A - 1, B + 1).
public export
auditReactionKineticsProof : Bool
auditReactionKineticsProof =
  let initSt : ChemicalState = singletonCarrier SpeciesA (intToBoxInt 10) <+> singletonCarrier SpeciesB (intToBoxInt 0)
      rxn : ReactionChannel = MkChannel 1 [MkDelta SpeciesA (intToBoxInt (-1)), MkDelta SpeciesB (intToBoxInt 1)] (intToBoxInt 1)
      finalSt = runReactionTrajectoryNat 5 rxn initSt
      countA = lookupCarrier SpeciesA finalSt
      countB = lookupCarrier SpeciesB finalSt
      totalMass = countA + countB
  in countA == intToBoxInt 5 && countB == intToBoxInt 5 && totalMass == intToBoxInt 10

||| Audits that Water Synthesis multi-token firing strictly conserves Hydrogen and Oxygen atoms:
public export
auditWaterSynthesisMultiTokenProof : Bool
auditWaterSynthesisMultiTokenProof =
  let initial = the (TransitionCarrier MolecularSpecies)
                  (singletonCarrier H2 (intToBoxInt 2) <+> singletonCarrier O2 (intToBoxInt 1))
  in case fireWaterSynthesisMultiToken initial of
       Just finalState =>
         boxEq (totalHAtoms initial) (totalHAtoms finalState) &&
         boxEq (totalOAtoms initial) (totalOAtoms finalState) &&
         boxEq (totalHAtoms finalState) (intToBoxInt 4) &&
         boxEq (totalOAtoms finalState) (intToBoxInt 2)
       Nothing => False

||| Audits that Methane Combustion multi-token firing strictly conserves C, H, and O atoms:
public export
auditMethaneCombustionMultiTokenProof : Bool
auditMethaneCombustionMultiTokenProof =
  let initial = the (TransitionCarrier MolecularSpecies)
                  (singletonCarrier CH4 (intToBoxInt 1) <+> singletonCarrier O2 (intToBoxInt 2))
  in case fireMethaneCombustionMultiToken initial of
       Just finalState =>
         boxEq (totalCAtoms initial) (totalCAtoms finalState) &&
         boxEq (totalHAtoms initial) (totalHAtoms finalState) &&
         boxEq (totalOAtoms initial) (totalOAtoms finalState) &&
         boxEq (totalCAtoms finalState) (intToBoxInt 1) &&
         boxEq (totalHAtoms finalState) (intToBoxInt 4) &&
         boxEq (totalOAtoms finalState) (intToBoxInt 4)
       Nothing => False

||| Audits that Haber-Bosch Ammonia Synthesis multi-token firing strictly conserves N and H atoms:
public export
auditHaberBoschMultiTokenProof : Bool
auditHaberBoschMultiTokenProof =
  let initial = the (TransitionCarrier MolecularSpecies)
                  (singletonCarrier N2 (intToBoxInt 1) <+> singletonCarrier H2 (intToBoxInt 3))
  in case fireHaberBoschMultiToken initial of
       Just finalState =>
         boxEq (totalNAtoms initial) (totalNAtoms finalState) &&
         boxEq (totalHAtoms initial) (totalHAtoms finalState) &&
         boxEq (totalNAtoms finalState) (intToBoxInt 2) &&
         boxEq (totalHAtoms finalState) (intToBoxInt 6)
       Nothing => False

||| Compile-time witness: Water molecule atom lift reduces definitionally.
public export
0 prfWaterMoleculeAtomLift :
  boxEq (totalHAtoms (singletonCarrier H2O (intToBoxInt 2))) (intToBoxInt 4) = True
prfWaterMoleculeAtomLift = Refl

||| Combined audit verifying all molecular reaction kinetics and atom conservation.
public export
auditMolecularReactionKineticsProof : Bool
auditMolecularReactionKineticsProof =
  auditReactionKineticsProof &&
  auditWaterSynthesisConservation &&
  auditMethaneCombustionConservation &&
  auditHaberBoschConservation &&
  auditWaterSynthesisMultiTokenProof &&
  auditMethaneCombustionMultiTokenProof &&
  auditHaberBoschMultiTokenProof
