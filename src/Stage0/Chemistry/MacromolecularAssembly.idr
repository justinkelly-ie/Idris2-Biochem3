module Stage0.Chemistry.MacromolecularAssembly

import Stage0.BoxInt
import Stage0.Multiset
import Stage0.Token
import Stage0.Chemistry.MolecularAggregation
import Stage1.UnixelFraction
import Stage1.Chemistry.MolecularBonding
import Stage1.Chemistry.WatsonCrickBasePairing
import Stage0.Hadron.StellarNucleosynthesis
import Stage1.Hadron.StellarNuclei
import Data.List

%default total

------------------------------------------------------------------------
-- 1. MACROMOLECULAR ASSEMBLY & HEAVY NUCLEI
------------------------------------------------------------------------

||| Macromolecular Structure Specification.
public export
data MacromoleculeSpec =
    LipidBilayerMembrane
  | RNADoubleHelix
  | CatalyticEnzymeComplex
  | HemeCofactorComplex
  | ATPMetabolicCarrier

||| Backward-compatible alias for iron-coordinated cofactor complex:
public export
Iron56HeavyNucleus : MacromoleculeSpec
Iron56HeavyNucleus = HemeCofactorComplex

public export
Eq MacromoleculeSpec where
  LipidBilayerMembrane   == LipidBilayerMembrane   = True
  RNADoubleHelix         == RNADoubleHelix         = True
  CatalyticEnzymeComplex == CatalyticEnzymeComplex = True
  HemeCofactorComplex    == HemeCofactorComplex    = True
  ATPMetabolicCarrier    == ATPMetabolicCarrier    = True
  _                      == _                      = False

public export
specRank : MacromoleculeSpec -> Nat
specRank LipidBilayerMembrane   = 1
specRank RNADoubleHelix         = 2
specRank CatalyticEnzymeComplex = 3
specRank HemeCofactorComplex    = 4
specRank ATPMetabolicCarrier    = 5

public export
Ord MacromoleculeSpec where
  compare x y = compare (specRank x) (specRank y)

public export
DiscreteCoord MacromoleculeSpec where

public export
Show MacromoleculeSpec where
  show LipidBilayerMembrane   = "Lipid Bilayer Membrane"
  show RNADoubleHelix         = "RNA Double Helix"
  show CatalyticEnzymeComplex = "Catalytic Enzyme Complex"
  show HemeCofactorComplex    = "Heme Cofactor Complex (Fe-coordinated)"
  show ATPMetabolicCarrier    = "ATP Metabolic Carrier (25Q)"

||| Computes exact fundamental mass token count for an Iron-56 nucleus observed from upstream NuclearMatter:
public export
iron56MassTokens : BoxInt
iron56MassTokens = stellarNucleusMassTokens Iron56

||| Computes total hydrogen bond capacity of an RNA strand with n base pairs.
public export
rnaHydrogenBondCapacity : (numGC : Nat) -> (numAU : Nat) -> Nat
rnaHydrogenBondCapacity numGC numAU = (3 * numGC) + (2 * numAU)

------------------------------------------------------------------------
-- 3. CANONICAL CHEMICAL ASSEMBLY STATE & TRANSITIONS
------------------------------------------------------------------------

||| Stoichiometric turnover ratio of ATP synthesis per catalytic enzyme complex.
public export
atpTurnoverRatioPerEnzyme : BoxInt
atpTurnoverRatioPerEnzyme = intToBoxInt 30

||| Fundamental free energy quantum stored per high-energy phosphoanhydride bond (25Q).
public export
atpPhosphateEnergyQuantum : BoxInt
atpPhosphateEnergyQuantum = intToBoxInt 25

||| Maximum metabolic ATP free energy yield for the living observer state (30 * 25 = 750Q).
public export
maxObserverMetabolicYield : BoxInt
maxObserverMetabolicYield = atpTurnoverRatioPerEnzyme * atpPhosphateEnergyQuantum

||| Canonical vacuum chemistry state.
public export
canonicalChemistryState : Carrier MacromoleculeSpec
canonicalChemistryState = BoxLeaf

||| Advances chemical macromolecular assembly during the pre-biotic organic chemistry epoch (k ∈ [21, 37]):
||| Synthesizes lipid membranes, RNA strands, and 30 ATP molecules yielding 750Q metabolic energy.
public export
stepChemicalAssembly : (k : Nat) -> Carrier MacromoleculeSpec -> (Carrier MacromoleculeSpec, BoxInt)
stepChemicalAssembly k molecules =
  if k >= 21 && k < 38
    then let nextMol = singletonCarrier LipidBilayerMembrane (intToBoxInt 1)
                       <+> singletonCarrier RNADoubleHelix (intToBoxInt 1)
                       <+> singletonCarrier ATPMetabolicCarrier atpTurnoverRatioPerEnzyme
                       <+> molecules
             atpYield = maxObserverMetabolicYield
         in (nextMol, atpYield)
    else if k >= 38
      then (molecules, maxObserverMetabolicYield)
      else (molecules, intToBoxInt 0)

||| Returns the baryonic nucleon count for assembled macromolecules:
||| - LipidBilayerMembrane   = 34 (1 H2O (18) + 1 CH4 (16))
||| - RNADoubleHelix         = 36 (2 H2O (36))
||| - CatalyticEnzymeComplex = 44 (1 CO2 (44))
||| - Iron56HeavyNucleus     = 56
||| - ATPMetabolicCarrier    = 0 (25Q phosphate bond energy quantum)
public export
macromoleculeNucleonCount : MacromoleculeSpec -> Nat
macromoleculeNucleonCount LipidBilayerMembrane   = 34
macromoleculeNucleonCount RNADoubleHelix         = 36
macromoleculeNucleonCount CatalyticEnzymeComplex = 44
macromoleculeNucleonCount HemeCofactorComplex     = stellarNucleonCount ElemFe
macromoleculeNucleonCount ATPMetabolicCarrier    = 0

||| Maps a MacromoleculeSpec token into its constituent volatile MoleculeToken multiset:
public export
macromoleculeTokenToMolecules : Token MacromoleculeSpec -> Carrier MoleculeToken
macromoleculeTokenToMolecules (MkToken LipidBilayerMembrane) =
  singletonCarrier WaterMoleculeToken (intToBoxInt 1) <+> singletonCarrier MethaneToken (intToBoxInt 1)
macromoleculeTokenToMolecules (MkToken RNADoubleHelix) =
  singletonCarrier WaterMoleculeToken (intToBoxInt 2)
macromoleculeTokenToMolecules (MkToken CatalyticEnzymeComplex) =
  singletonCarrier CarbonDioxideToken (intToBoxInt 1)
macromoleculeTokenToMolecules (MkToken _) = BoxLeaf

||| Free monoid extension lifting MacromoleculeSpec carriers into constituent MoleculeToken carriers:
public export
liftMacromoleculeToMolecules : Carrier MacromoleculeSpec -> Carrier MoleculeToken
liftMacromoleculeToMolecules = liftCarrier macromoleculeTokenToMolecules

||| Homomorphic tally of total nucleons across a macromolecule carrier.
public export
totalMacromoleculeNucleonCount : Carrier MacromoleculeSpec -> BoxInt
totalMacromoleculeNucleonCount =
  foldBoxTreeL
    (\acc, (spec, (MkBoxInt w)) => addBox (MkBoxInt (cast (macromoleculeNucleonCount spec) * w)) acc)
    (MkBoxInt 0)

||| Stoichiometric macromolecular assembly during epochs k in [26, 37]:
||| Consumes volatile molecules (2 H2O -> RNA, 1 H2O + 1 CH4 -> Lipid, 1 CO2 -> Enzyme)
||| via transmuteCarrier and macromoleculeTokenToMolecules,
||| strictly conserving baryonic nucleon count across the Molecule -> Macromolecule transition.
public export
stepChemicalAssemblyStoichiometric :
  (k : Nat) ->
  Carrier MoleculeToken ->
  Carrier MacromoleculeSpec ->
  (Carrier MoleculeToken, Carrier MacromoleculeSpec, BoxInt)
stepChemicalAssemblyStoichiometric k mols chem =
  if k >= 26 && k < 38
    then let (m1, c1, _) = transmuteCarrier (intToBoxInt 1)
                             (macromoleculeTokenToMolecules (MkToken RNADoubleHelix))
                             (singletonCarrier RNADoubleHelix (intToBoxInt 1))
                             mols chem
             (m2, c2, _) = transmuteCarrier (intToBoxInt 1)
                             (macromoleculeTokenToMolecules (MkToken LipidBilayerMembrane))
                             (singletonCarrier LipidBilayerMembrane (intToBoxInt 1))
                             m1 c1
             (m3, c3, _) = transmuteCarrier (intToBoxInt 1)
                             (macromoleculeTokenToMolecules (MkToken CatalyticEnzymeComplex))
                             (singletonCarrier CatalyticEnzymeComplex (intToBoxInt 1))
                             m2 c2
             c4 = c3 <+> singletonCarrier ATPMetabolicCarrier atpTurnoverRatioPerEnzyme
         in (m3, c4, maxObserverMetabolicYield)
    else if k >= 38
      then (mols, chem, maxObserverMetabolicYield)
      else (mols, chem, intToBoxInt 0)

------------------------------------------------------------------------
-- 2. FORMAL INVARIANT AUDIT PROOFS
------------------------------------------------------------------------

||| Audits Macromolecular Assembly & Iron-56 Token Conservation:
||| 1. Iron-56 carries exactly 1512 mass tokens (56 * 27).
||| 2. RNA strand with 10 GC pairs and 10 AU pairs carries 50 H-bonds (30 + 20).
public export
auditMacromolecularAssemblyProof : Bool
auditMacromolecularAssemblyProof =
  iron56MassTokens == intToBoxInt 1512 &&
  rnaHydrogenBondCapacity 10 10 == 50
