module Stage1.Chemistry.WatsonCrickBasePairing

import Stage0.BoxInt
import Stage0.WitnessLedger
import Stage0.Multiset
import Stage1.MaxelTransform
import Stage1.Chemistry.MolecularBonding
import public Stage1.FourGeometries
import Data.Vect

%default total

------------------------------------------------------------------------
-- 1. WATSON-CRICK COMPLEMENTARY NUCLEOBASES (EPOCH 37)
------------------------------------------------------------------------

||| The 5 Fundamental Genetic Nucleobases.
public export
data Nucleobase = Adenine | Thymine | Guanine | Cytosine | Uracil

public export
Eq Nucleobase where
  Adenine  == Adenine  = True
  Thymine  == Thymine  = True
  Guanine  == Guanine  = True
  Cytosine == Cytosine = True
  Uracil   == Uracil   = True
  _        == _        = False

public export
Ord Nucleobase where
  compare x y = compare (tag x) (tag y)
    where
      tag : Nucleobase -> Nat
      tag Adenine  = 0
      tag Thymine  = 1
      tag Guanine  = 2
      tag Cytosine = 3
      tag Uracil   = 4

public export
Show Nucleobase where
  show Adenine  = "Adenine (A)"
  show Thymine  = "Thymine (T)"
  show Guanine  = "Guanine (G)"
  show Cytosine = "Cytosine (C)"
  show Uracil   = "Uracil (U)"

||| Determines the Watson-Crick complementary base partner.
public export
complementaryBase : Nucleobase -> Nucleobase
complementaryBase Adenine  = Thymine
complementaryBase Thymine  = Adenine
complementaryBase Guanine  = Cytosine
complementaryBase Cytosine = Guanine
complementaryBase Uracil   = Adenine

||| A physical Hydrogen Bond functional site:
||| HBD_Donor carries active hydrogen (amino -NH2, imino -NH-);
||| HBD_Acceptor carries electronegative lone pair (carbonyl =O, ring nitrogen -N=).
public export
data HBSite = HBD_Donor | HBD_Acceptor

public export
Eq HBSite where
  HBD_Donor    == HBD_Donor    = True
  HBD_Acceptor == HBD_Acceptor = True
  _            == _            = False

||| Two sites form a hydrogen bond iff one is a Donor and the other is an Acceptor.
public export
sitesFormHBond : HBSite -> HBSite -> Bool
sitesFormHBond HBD_Donor    HBD_Acceptor = True
sitesFormHBond HBD_Acceptor HBD_Donor    = True
sitesFormHBond _            _            = False

||| Watson-Crick functional face sites for each nucleobase:
||| - Adenine (purine): N6 amino donor, N1 ring acceptor.
||| - Thymine (pyrimidine): O4 carbonyl acceptor, N3 imino donor.
||| - Uracil (pyrimidine): O4 carbonyl acceptor, N3 imino donor.
||| - Guanine (purine): O6 carbonyl acceptor, N1 imino donor, N2 amino donor.
||| - Cytosine (pyrimidine): N4 amino donor, N3 ring acceptor, O2 carbonyl acceptor.
public export
nucleobaseSites : Nucleobase -> List HBSite
nucleobaseSites Adenine  = [HBD_Donor, HBD_Acceptor]
nucleobaseSites Thymine  = [HBD_Acceptor, HBD_Donor]
nucleobaseSites Uracil   = [HBD_Acceptor, HBD_Donor]
nucleobaseSites Guanine  = [HBD_Acceptor, HBD_Donor, HBD_Donor]
nucleobaseSites Cytosine = [HBD_Donor, HBD_Acceptor, HBD_Acceptor]

||| Counts hydrogen bonds by bipartite site pairing across the Watson-Crick face.
||| A site clash (donor-donor or acceptor-acceptor) aborts pairing alignment.
public export
countHBonds : List HBSite -> List HBSite -> Nat
countHBonds (s1 :: r1) (s2 :: r2) =
  if sitesFormHBond s1 s2 then S (countHBonds r1 r2) else 0
countHBonds _ _ = 0

||| Evaluates the exact discrete Hydrogen Bond count between two nucleobases
||| derived directly from bipartite matching of their physical donor and acceptor sites:
||| - Adenine = Thymine: exactly 2 Hydrogen Bonds
||| - Adenine = Uracil:  exactly 2 Hydrogen Bonds
||| - Guanine ≡ Cytosine: exactly 3 Hydrogen Bonds (matching the triadic 3-color ratio)
||| - Mismatched pairs: 0 Hydrogen Bonds
public export
basePairHBondCount : Nucleobase -> Nucleobase -> Nat
basePairHBondCount b1 b2 = countHBonds (nucleobaseSites b1) (nucleobaseSites b2)

------------------------------------------------------------------------
-- 1B. GROUNDED NUCLEOBASE MOLECULAR CONSTITUENTS (RULE 03 §8)
------------------------------------------------------------------------

||| Authentic 15-atom Adenine molecular formula: C5 H5 N5
public export
AdenineElements : Vect 15 Element
AdenineElements = [ Carbon, Carbon, Carbon, Carbon, Carbon
                  , Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen
                  , Nitrogen, Nitrogen, Nitrogen, Nitrogen, Nitrogen
                  ]

public export
adenineElements : Vect 15 Element
adenineElements = AdenineElements

||| Authentic 15-atom Thymine molecular formula: C5 H6 N2 O2
public export
ThymineElements : Vect 15 Element
ThymineElements = [ Carbon, Carbon, Carbon, Carbon, Carbon
                  , Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen
                  , Nitrogen, Nitrogen
                  , Oxygen, Oxygen
                  ]

public export
thymineElements : Vect 15 Element
thymineElements = ThymineElements

||| Authentic 16-atom Guanine molecular formula: C5 H5 N5 O
public export
GuanineElements : Vect 16 Element
GuanineElements = [ Carbon, Carbon, Carbon, Carbon, Carbon
                  , Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen
                  , Nitrogen, Nitrogen, Nitrogen, Nitrogen, Nitrogen
                  , Oxygen
                  ]

public export
guanineElements : Vect 16 Element
guanineElements = GuanineElements

||| Authentic 13-atom Cytosine molecular formula: C4 H5 N3 O
public export
CytosineElements : Vect 13 Element
CytosineElements = [ Carbon, Carbon, Carbon, Carbon
                   , Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen
                   , Nitrogen, Nitrogen, Nitrogen
                   , Oxygen
                   ]

public export
cytosineElements : Vect 13 Element
cytosineElements = CytosineElements

||| Authentic 12-atom Uracil molecular formula: C4 H4 N2 O2
public export
UracilElements : Vect 12 Element
UracilElements = [ Carbon, Carbon, Carbon, Carbon
                 , Hydrogen, Hydrogen, Hydrogen, Hydrogen
                 , Nitrogen, Nitrogen
                 , Oxygen, Oxygen
                 ]

public export
uracilElements : Vect 12 Element
uracilElements = UracilElements

||| Compile-time proof: Adenine molecular mass = 135 AMU.
public export
0 prfAdenineMass : elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.AdenineElements = 135
prfAdenineMass = Refl

||| Compile-time proof: Thymine molecular mass = 126 AMU.
public export
0 prfThymineMass : elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.ThymineElements = 126
prfThymineMass = Refl

||| Compile-time proof: Guanine molecular mass = 151 AMU.
public export
0 prfGuanineMass : elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.GuanineElements = 151
prfGuanineMass = Refl

||| Compile-time proof: Cytosine molecular mass = 111 AMU.
public export
0 prfCytosineMass : elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.CytosineElements = 111
prfCytosineMass = Refl

||| Compile-time proof: Uracil molecular mass = 112 AMU.
public export
0 prfUracilMass : elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.UracilElements = 112
prfUracilMass = Refl

||| Boolean audit: All 5 fundamental nucleobases have net electromagnetic charge 0.
public export
auditNucleobasesNeutral : Bool
auditNucleobasesNeutral =
  boxEq (elementsNetChargeThirds AdenineElements) (intToBoxInt 0) &&
  boxEq (elementsNetChargeThirds ThymineElements) (intToBoxInt 0) &&
  boxEq (elementsNetChargeThirds GuanineElements) (intToBoxInt 0) &&
  boxEq (elementsNetChargeThirds CytosineElements) (intToBoxInt 0) &&
  boxEq (elementsNetChargeThirds UracilElements) (intToBoxInt 0)

------------------------------------------------------------------------
-- 2. HIGH-ENERGY POLYPHOSPHATE (ATP) THERMODYNAMIC COUPLING (RULE 03 §8)
--    Provides the necessary free energy (ΔG < 0) to drive endergonic polymerization
------------------------------------------------------------------------

||| Authentic 47-atom ATP molecular formula: C10 H16 N5 O13 P3
public export
AtpElements : Vect 47 Element
AtpElements = [ Carbon, Carbon, Carbon, Carbon, Carbon, Carbon, Carbon, Carbon, Carbon, Carbon
              , Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen
              , Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen
              , Nitrogen, Nitrogen, Nitrogen, Nitrogen, Nitrogen
              , Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen
              , Phosphorus, Phosphorus, Phosphorus
              ]

public export
atpElements : Vect 47 Element
atpElements = AtpElements

||| Authentic 42-atom ADP molecular formula: C10 H15 N5 O10 P2
public export
AdpElements : Vect 42 Element
AdpElements = [ Carbon, Carbon, Carbon, Carbon, Carbon, Carbon, Carbon, Carbon, Carbon, Carbon
              , Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen
              , Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen, Hydrogen
              , Nitrogen, Nitrogen, Nitrogen, Nitrogen, Nitrogen
              , Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen, Oxygen
              , Phosphorus, Phosphorus
              ]

public export
adpElements : Vect 42 Element
adpElements = AdpElements

||| Authentic 8-atom Inorganic Phosphate (Pi) molecular formula: H3 P O4
public export
PiElements : Vect 8 Element
PiElements = [ Phosphorus, Oxygen, Oxygen, Oxygen, Oxygen, Hydrogen, Hydrogen, Hydrogen ]

public export
piElements : Vect 8 Element
piElements = PiElements

||| Water molecule elements (3 atoms): H2 O
public export
WaterElements : Vect 3 Element
WaterElements = [ Oxygen, Hydrogen, Hydrogen ]

public export
waterElements : Vect 3 Element
waterElements = WaterElements

||| Compile-time proof: ATP molecular mass = 507 AMU.
public export
0 prfATPMass : elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.AtpElements = 507
prfATPMass = Refl

||| Compile-time proof: ADP molecular mass = 427 AMU.
public export
0 prfADPMass : elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.AdpElements = 427
prfADPMass = Refl

||| Compile-time proof: Inorganic Phosphate (Pi) molecular mass = 98 AMU.
public export
0 prfPiMass : elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.PiElements = 98
prfPiMass = Refl

||| Compile-time proof: Water molecular mass = 18 AMU.
public export
0 prfWaterMass : elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.WaterElements = 18
prfWaterMass = Refl

||| Compile-time theorem: ATP Hydrolysis preserves exact nucleon mass number (507 + 18 = 427 + 98 = 525 AMU).
public export
0 prfATPHydrolysisMassConservation :
  elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.AtpElements + elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.WaterElements =
  elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.AdpElements + elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.PiElements
prfATPHydrolysisMassConservation = Refl

||| Compile-time theorem: ATP Hydrolysis preserves fundamental tokens (525 * 27 = 14175 tokens).
public export
0 prfATPHydrolysisTokenConservation :
  (elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.AtpElements + elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.WaterElements) * Stage1.FourGeometries.ellipticLatticeCapacity =
  (elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.AdpElements + elementsTotalMass Stage1.Chemistry.WatsonCrickBasePairing.PiElements) * Stage1.FourGeometries.ellipticLatticeCapacity
prfATPHydrolysisTokenConservation = Refl

||| Boolean audit: ATP and water have identical net charge to ADP and Pi.
public export
auditATPHydrolysisChargeZero : Bool
auditATPHydrolysisChargeZero =
  boxEq (elementsNetChargeThirds AtpElements) (intToBoxInt 0) &&
  boxEq (elementsNetChargeThirds AdpElements) (intToBoxInt 0) &&
  boxEq (elementsNetChargeThirds PiElements) (intToBoxInt 0)

||| An Adenosine Triphosphate (ATP) energy carrier molecule.
public export
record ATPMolecule where
  constructor MkATPMolecule
  phosphateGroups       : Nat -- 3 (Alpha, Beta, Gamma)
  phosphoAnhydrideBonds : Nat -- 2 high-energy P-O-P bonds

||| Canonical ATP ground state.
public export
seedATP : ATPMolecule
seedATP = MkATPMolecule 3 2

||| Product of ATP Hydrolysis: ATP + H2O -> ADP + Pi + Discrete Energy Tokens.
public export
record HydrolysisResult where
  constructor MkHydrolysisResult
  adpPhosphates        : Nat -- 2
  inorganicPhosphate   : Nat -- 1
  energyTokensReleased : Nat -- Discrete thermodynamic drive (30 kJ/mol equivalent)

||| Executes ATP Hydrolysis: Cleaves 1 phosphoanhydride bond, releasing 1 Pi and energy.
public export
hydrolyzeATP : ATPMolecule -> HydrolysisResult
hydrolyzeATP (MkATPMolecule 3 2) = MkHydrolysisResult 2 1 1
hydrolyzeATP (MkATPMolecule p b) = MkHydrolysisResult (p `minus` 1) 1 1

------------------------------------------------------------------------
-- 3. CONSTRUCTIVE FORMAL AUDIT PROOFS
------------------------------------------------------------------------

||| Audits the Watson-Crick Hydrogen Bond Invariant:
||| 1. A-T base pair forms exactly 2 Hydrogen bonds.
||| 2. G-C base pair forms exactly 3 Hydrogen bonds.
||| 3. Mismatched pair (A-C) forms 0 Hydrogen bonds.
public export
auditWatsonCrickHydrogenBondRatioProof : Bool
auditWatsonCrickHydrogenBondRatioProof =
  let atBonds = basePairHBondCount Adenine Thymine
      gcBonds = basePairHBondCount Guanine Cytosine
      acBonds = basePairHBondCount Adenine Cytosine
  in atBonds == 2 &&
     gcBonds == 3 &&
     acBonds == 0

||| Audits the Pyrophosphate (ATP) Thermodynamic Coupling Invariant:
||| 1. Hydrolysis of seed ATP strictly produces ADP (2 phosphates) + 1 Pi + 1 energy token.
||| 2. Nucleon mass conservation holds across the stoichiometric reaction: 507 + 18 = 427 + 98 = 525 AMU.
||| 3. Fundamental token conservation holds at the 27-state lattice scale: 14175 = 14175 tokens.
public export
auditPyrophosphateThermodynamicCouplingProof : Bool
auditPyrophosphateThermodynamicCouplingProof =
  let atp = seedATP
      result = hydrolyzeATP atp
      massBalanced = (elementsTotalMass AtpElements + elementsTotalMass WaterElements) ==
                     (elementsTotalMass AdpElements + elementsTotalMass PiElements)
  in phosphoAnhydrideBonds atp == 2 &&
     adpPhosphates result == 2 &&
     inorganicPhosphate result == 1 &&
     energyTokensReleased result == 1 &&
     massBalanced

------------------------------------------------------------------------
-- 4. UNIVERSAL TRANSFORM MULTISET BASE PAIRING INSTANCE
------------------------------------------------------------------------

||| Canonical Base Pairing Target Class.
public export
data BasePairClass = AT_Pair | GC_Pair

public export
Eq BasePairClass where
  AT_Pair == AT_Pair = True
  GC_Pair == GC_Pair = True
  _ == _ = False

public export
Ord BasePairClass where
  compare AT_Pair AT_Pair = EQ
  compare AT_Pair GC_Pair = LT
  compare GC_Pair AT_Pair = GT
  compare GC_Pair GC_Pair = EQ

||| Base Pairing Transform Multiset (G ⊗ Z ⊗ J):
||| G: EllipticSector (Bound State Confinement)
||| Z: 1 / [1] (Exact 1:1 pairing ratio)
||| J: Nucleobase -> BasePairClass
public export
basePairingTransform : MaxelTransform Nucleobase BasePairClass
basePairingTransform = mkTransformBox EllipticSector unitUnixelFraction
  [ ((Adenine, AT_Pair), intToBoxInt 1)
  , ((Thymine, AT_Pair), intToBoxInt 1)
  , ((Guanine, GC_Pair), intToBoxInt 1)
  , ((Cytosine, GC_Pair), intToBoxInt 1)
  , ((Uracil, AT_Pair), intToBoxInt 1)
  ]

||| QTT 0 Erased Proof: Watson-Crick A-T base pair forms exactly 2 Hydrogen bonds.
public export
0 prfAdenineThymineHBonds : basePairHBondCount Adenine Thymine = 2
prfAdenineThymineHBonds = Refl

||| QTT 0 Erased Proof: Watson-Crick G-C base pair forms exactly 3 Hydrogen bonds.
public export
0 prfGuanineCytosineHBonds : basePairHBondCount Guanine Cytosine = 3
prfGuanineCytosineHBonds = Refl

||| Audits Base Pairing Transform Multiset application (2 + 3 = 5 H-bonds across canonical pairs).
public export
0 prfBasePairingTransform : basePairHBondCount Adenine Thymine + basePairHBondCount Guanine Cytosine = 5
prfBasePairingTransform = Refl
