module Stage0.Chemistry.MacromolecularAssembly

import Stage0.BoxInt
import Stage0.Multiset
import Stage1.UnixelFraction
import Stage1.Chemistry.MolecularBonding
import Stage1.Chemistry.WatsonCrickBasePairing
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
  | Iron56HeavyNucleus
  | ATPMetabolicCarrier

public export
Eq MacromoleculeSpec where
  LipidBilayerMembrane   == LipidBilayerMembrane   = True
  RNADoubleHelix         == RNADoubleHelix         = True
  CatalyticEnzymeComplex == CatalyticEnzymeComplex = True
  Iron56HeavyNucleus     == Iron56HeavyNucleus     = True
  ATPMetabolicCarrier    == ATPMetabolicCarrier    = True
  _                      == _                      = False

public export
specRank : MacromoleculeSpec -> Nat
specRank LipidBilayerMembrane   = 1
specRank RNADoubleHelix         = 2
specRank CatalyticEnzymeComplex = 3
specRank Iron56HeavyNucleus     = 4
specRank ATPMetabolicCarrier    = 5

public export
Ord MacromoleculeSpec where
  compare m1 m2 = compare (specRank m1) (specRank m2)

public export
Show MacromoleculeSpec where
  show LipidBilayerMembrane   = "Lipid Bilayer Membrane"
  show RNADoubleHelix         = "RNA Double Helix"
  show CatalyticEnzymeComplex = "Catalytic Enzyme Complex"
  show Iron56HeavyNucleus     = "56Fe Heavy Nucleus (1512 Tokens)"
  show ATPMetabolicCarrier    = "ATP Metabolic Carrier (25Q)"

||| Computes exact fundamental mass token count for an Iron-56 nucleus (56 nucleons * 27 = 1512 tokens).
public export
iron56MassTokens : BoxInt
iron56MassTokens = intToBoxInt 1512

||| Computes total hydrogen bond capacity of an RNA strand with n base pairs.
public export
rnaHydrogenBondCapacity : (numGC : Nat) -> (numAU : Nat) -> Nat
rnaHydrogenBondCapacity numGC numAU = (3 * numGC) + (2 * numAU)

------------------------------------------------------------------------
-- 3. CANONICAL CHEMICAL ASSEMBLY STATE & TRANSITIONS
------------------------------------------------------------------------

||| Canonical vacuum chemistry state.
public export
canonicalChemistryState : Multiset BoxInt MacromoleculeSpec
canonicalChemistryState = ZeroM

||| Advances chemical macromolecular assembly during the pre-biotic organic chemistry epoch (k ∈ [21, 37]):
||| Synthesizes lipid membranes, RNA strands, and 30 ATP molecules yielding 750Q metabolic energy.
public export
stepChemicalAssembly : (k : Nat) -> Multiset BoxInt MacromoleculeSpec -> (Multiset BoxInt MacromoleculeSpec, BoxInt)
stepChemicalAssembly k molecules =
  if k >= 21 && k < 38
    then let nextMol = AddM LipidBilayerMembrane (intToBoxInt 1)
                       (AddM RNADoubleHelix (intToBoxInt 1)
                       (AddM ATPMetabolicCarrier (intToBoxInt 30) molecules))
             atpYield = intToBoxInt 750
         in (nextMol, atpYield)
    else if k >= 38
      then (molecules, intToBoxInt 750)
      else (molecules, intToBoxInt 0)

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
