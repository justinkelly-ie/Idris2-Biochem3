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

||| Discrete chemical state: multiset tally of species populations.
public export
0 ChemicalState : Type
ChemicalState = TransitionState SpeciesToken

||| Deforested stream generator simulating chemical reaction trajectory over consecutive steps.
public export
streamReactionKinetics : ReactionChannel -> ChemicalState -> FusedStream ChemicalState
streamReactionKinetics = streamTransitionTrajectory

||| Runs a fueled reaction kinetics trajectory using stream fold.
public export
runReactionTrajectory : Fuel -> ReactionChannel -> ChemicalState -> ChemicalState
runReactionTrajectory = runTransitionTrajectory

||| Runs a reaction kinetics trajectory over Nat fuel.
public export
runReactionTrajectoryNat : Nat -> ReactionChannel -> ChemicalState -> ChemicalState
runReactionTrajectoryNat = runTransitionTrajectoryNat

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
Show MolecularSpecies where
  show H2  = "H2"
  show O2  = "O2"
  show H2O = "H2O"
  show CO2 = "CO2"
  show CH4 = "CH4"
  show N2  = "N2"
  show NH3 = "NH3"

||| Hydrogen atom count weight table per molecule.
public export
hAtomWeightTable : List (MolecularSpecies, BoxInt)
hAtomWeightTable =
  [ (H2, intToBoxInt 2)
  , (O2, intToBoxInt 0)
  , (H2O, intToBoxInt 2)
  , (CO2, intToBoxInt 0)
  , (CH4, intToBoxInt 4)
  , (N2, intToBoxInt 0)
  , (NH3, intToBoxInt 3)
  ]

||| Oxygen atom count weight table per molecule.
public export
oAtomWeightTable : List (MolecularSpecies, BoxInt)
oAtomWeightTable =
  [ (H2, intToBoxInt 0)
  , (O2, intToBoxInt 2)
  , (H2O, intToBoxInt 1)
  , (CO2, intToBoxInt 2)
  , (CH4, intToBoxInt 0)
  , (N2, intToBoxInt 0)
  , (NH3, intToBoxInt 0)
  ]

||| Carbon atom count weight table per molecule.
public export
cAtomWeightTable : List (MolecularSpecies, BoxInt)
cAtomWeightTable =
  [ (H2, intToBoxInt 0)
  , (O2, intToBoxInt 0)
  , (H2O, intToBoxInt 0)
  , (CO2, intToBoxInt 1)
  , (CH4, intToBoxInt 1)
  , (N2, intToBoxInt 0)
  , (NH3, intToBoxInt 0)
  ]

||| Nitrogen atom count weight table per molecule.
public export
nAtomWeightTable : List (MolecularSpecies, BoxInt)
nAtomWeightTable =
  [ (H2, intToBoxInt 0)
  , (O2, intToBoxInt 0)
  , (H2O, intToBoxInt 0)
  , (CO2, intToBoxInt 0)
  , (CH4, intToBoxInt 0)
  , (N2, intToBoxInt 2)
  , (NH3, intToBoxInt 1)
  ]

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
fireWaterSynthesisMultiToken : TransitionState MolecularSpecies -> Maybe (TransitionState MolecularSpecies)
fireWaterSynthesisMultiToken =
  fireMultiTokenTransition [toToken H2, toToken H2, toToken O2] [toToken H2O, toToken H2O]

||| Methane Combustion multi-token firing: CH4 + 2 O2 -> CO2 + 2 H2O:
public export
fireMethaneCombustionMultiToken : TransitionState MolecularSpecies -> Maybe (TransitionState MolecularSpecies)
fireMethaneCombustionMultiToken =
  fireMultiTokenTransition [toToken CH4, toToken O2, toToken O2] [toToken CO2, toToken H2O, toToken H2O]

||| Haber-Bosch Ammonia Synthesis multi-token firing: N2 + 3 H2 -> 2 NH3:
public export
fireHaberBoschMultiToken : TransitionState MolecularSpecies -> Maybe (TransitionState MolecularSpecies)
fireHaberBoschMultiToken =
  fireMultiTokenTransition [toToken N2, toToken H2, toToken H2, toToken H2] [toToken NH3, toToken NH3]

------------------------------------------------------------------------
-- 3c. FREE ADJUNCTION ATOMIC SPECIES HOMOMORPHISMS (Rule 03 §7)
------------------------------------------------------------------------

public export
hAtomCount : MolecularSpecies -> Nat
hAtomCount H2  = 2
hAtomCount H2O = 2
hAtomCount CH4 = 4
hAtomCount NH3 = 3
hAtomCount _   = 0

public export
oAtomCount : MolecularSpecies -> Nat
oAtomCount O2  = 2
oAtomCount H2O = 1
oAtomCount CO2 = 2
oAtomCount _   = 0

public export
cAtomCount : MolecularSpecies -> Nat
cAtomCount CO2 = 1
cAtomCount CH4 = 1
cAtomCount _   = 0

public export
nAtomCount : MolecularSpecies -> Nat
nAtomCount N2  = 2
nAtomCount NH3 = 1
nAtomCount _   = 0

||| Total Hydrogen atom count tally across a molecular multiset:
public export
totalHAtoms : Multiset BoxInt MolecularSpecies -> BoxInt
totalHAtoms ZeroM = MkBoxInt 0
totalHAtoms (AddM m (MkBoxInt w) rest) =
  addBox (MkBoxInt (cast (hAtomCount m) * w)) (totalHAtoms rest)

||| Total Oxygen atom count tally across a molecular multiset:
public export
totalOAtoms : Multiset BoxInt MolecularSpecies -> BoxInt
totalOAtoms ZeroM = MkBoxInt 0
totalOAtoms (AddM m (MkBoxInt w) rest) =
  addBox (MkBoxInt (cast (oAtomCount m) * w)) (totalOAtoms rest)

||| Total Carbon atom count tally across a molecular multiset:
public export
totalCAtoms : Multiset BoxInt MolecularSpecies -> BoxInt
totalCAtoms ZeroM = MkBoxInt 0
totalCAtoms (AddM m (MkBoxInt w) rest) =
  addBox (MkBoxInt (cast (cAtomCount m) * w)) (totalCAtoms rest)

||| Total Nitrogen atom count tally across a molecular multiset:
public export
totalNAtoms : Multiset BoxInt MolecularSpecies -> BoxInt
totalNAtoms ZeroM = MkBoxInt 0
totalNAtoms (AddM m (MkBoxInt w) rest) =
  addBox (MkBoxInt (cast (nAtomCount m) * w)) (totalNAtoms rest)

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

||| Maps a molecular token to its constituent elemental atoms multiset:
public export
moleculeToAtoms : Token MolecularSpecies -> Multiset BoxInt ElementSpecies
moleculeToAtoms (MkToken H2)  = AddM ElemH (MkBoxInt 2) ZeroM
moleculeToAtoms (MkToken O2)  = AddM ElemO (MkBoxInt 2) ZeroM
moleculeToAtoms (MkToken H2O) = AddM ElemH (MkBoxInt 2) (AddM ElemO (MkBoxInt 1) ZeroM)
moleculeToAtoms (MkToken CO2) = AddM ElemC (MkBoxInt 1) (AddM ElemO (MkBoxInt 2) ZeroM)
moleculeToAtoms (MkToken CH4) = AddM ElemC (MkBoxInt 1) (AddM ElemH (MkBoxInt 4) ZeroM)
moleculeToAtoms (MkToken N2)  = AddM ElemN (MkBoxInt 2) ZeroM
moleculeToAtoms (MkToken NH3) = AddM ElemN (MkBoxInt 1) (AddM ElemH (MkBoxInt 3) ZeroM)

||| Free monoid adjunction canonical homomorphism lifting molecular multisets into elemental atom multisets:
public export
liftMoleculeToAtoms : Multiset BoxInt MolecularSpecies -> Multiset BoxInt ElementSpecies
liftMoleculeToAtoms = liftToken moleculeToAtoms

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
  let initSt : ChemicalState = AddM SpeciesA (intToBoxInt 10) (AddM SpeciesB (intToBoxInt 0) ZeroM)
      rxn : ReactionChannel = MkChannel 1 [MkDelta SpeciesA (intToBoxInt (-1)), MkDelta SpeciesB (intToBoxInt 1)] (intToBoxInt 1)
      finalSt = runReactionTrajectoryNat 5 rxn initSt
      countA = multiplicity SpeciesA finalSt
      countB = multiplicity SpeciesB finalSt
      totalMass = countA + countB
  in countA == intToBoxInt 5 && countB == intToBoxInt 5 && totalMass == intToBoxInt 10

||| Audits that Water Synthesis multi-token firing strictly conserves Hydrogen and Oxygen atoms:
public export
auditWaterSynthesisMultiTokenProof : Bool
auditWaterSynthesisMultiTokenProof =
  let initial = the (TransitionState MolecularSpecies)
                  (AddM H2 (intToBoxInt 2) (AddM O2 (intToBoxInt 1) ZeroM))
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
  let initial = the (TransitionState MolecularSpecies)
                  (AddM CH4 (intToBoxInt 1) (AddM O2 (intToBoxInt 2) ZeroM))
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
  let initial = the (TransitionState MolecularSpecies)
                  (AddM N2 (intToBoxInt 1) (AddM H2 (intToBoxInt 3) ZeroM))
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
  boxEq (totalHAtoms (AddM H2O (intToBoxInt 2) ZeroM)) (intToBoxInt 4) = True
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
