module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Tao Hou, Dmitriy Morozov,
   "Apex Representatives", arXiv:2502.17704 (v1), https://arxiv.org/abs/2502.17704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17704.Setup

/-!
# Apex Characterization in the Prism Complex

Formalization of the apex characterization of prism homology classes from Sections 2 and 5 of
Tamal K. Dey, Tao Hou, and Dmitriy Morozov, *Apex Representatives* (`arXiv:2502.17704v1`):

1. **Incoming quadrant inclusion maps and apex predicates**:
   - The eight inclusion-induced homology maps into the four quadrant apex spaces:
     `prismMapOCLeft`, `prismMapOCRight`, `prismMapCOLeft`, `prismMapCORight`,
     `prismMapCCLeft`, `prismMapCCRight`, `prismMapOOLeft`, `prismMapOORight`.
   - Apex homology class predicates `IsApexClassOC`, `IsApexClassCO`, `IsApexClassCC`,
     `IsApexClassOO` and apex representative predicates `IsApexRepOC`, `IsApexRepCO`,
     `IsApexRepCC`, `IsApexRepOO`.
2. **Closed-endpoint obstructions (`clm:closed-endpoint`)**:
   `closed_endpoint_OC`, `closed_endpoint_CO`, and `closed_endpoint_CC`.
3. **Open-endpoint obstructions (`clm:open-endpoint`)**:
   `open_endpoint_OC`, `open_endpoint_CO`, and `open_endpoint_OO`, proved via the triple long
   exact sequence (`ChainSubcomplex.range_relHomologyMap_eq_ker_tripleConnecting`).
4. **Apex representative characterization (`thm:apex-representatives`)**:
   `apex_representatives_OC`, `apex_representatives_CO`, `apex_representatives_CC`, and
   `apex_representatives_OO`.

In the open-open quadrant `K̄(b, d)` with `b < d`, shrinking either open endpoint enlarges the
relative boundary subcomplex `K̄_{-1}^b ⊔ K̄_d^{n+1}`, so the incoming pair inclusions are
`K̄(b - 1, d) → K̄(b, d)` and `K̄(b, d + 1) → K̄(b, d)`, acting on relative homology classes `[pz]`.

All results are proved under standard Lean axioms.

## Source correspondence

- Section 2 apex characterization table: `IsApexClass*`, `IsApexRep*`.
- Lemma 5.1 (`clm:closed-endpoint`): `closed_endpoint_OC`, `closed_endpoint_CO`,
  `closed_endpoint_CC`.
- Lemma 5.2 (`clm:open-endpoint`): `open_endpoint_OC`, `open_endpoint_CO`, `open_endpoint_OO`.
- Theorem 5.3 (`thm:apex-representatives`): `apex_representatives_OC`, `apex_representatives_CO`,
  `apex_representatives_CC`, `apex_representatives_OO`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17704

open AlgebraicTopology

universe v u

section
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

/-! ### 1. Incoming Quadrant Inclusion Maps and Apex Predicates -/

/-- Left incoming inclusion map `H_p(K̄(b - 1, d]) ⟶ H_p(K̄(b, d])`. -/
def prismMapOCLeft (b d : ℤ) (hbd : b ≤ d) (p : ℕ) :
    prismHomologyOC K R (b - 1) d (by omega) p ⟶ prismHomologyOC K R b d hbd p :=
  ChainSubcomplex.relHomologyMap
    (prismInterlevel_mono K R le_rfl (by omega))
    (prismInterlevel_mono K R le_rfl hbd)
    le_rfl
    (prismInterlevel_mono K R le_rfl (by omega))
    p

/-- Definitional unfolding of `prismMapOCLeft`. -/
theorem prismMapOCLeft_def (b d : ℤ) (hbd : b ≤ d) (p : ℕ) :
    prismMapOCLeft K R b d hbd p =
      ChainSubcomplex.relHomologyMap
        (prismInterlevel_mono K R le_rfl (by omega))
        (prismInterlevel_mono K R le_rfl hbd)
        le_rfl
        (prismInterlevel_mono K R le_rfl (by omega))
        p := by
  rw [prismMapOCLeft]

/-- Action of `prismMapOCLeft` on a relative homology class. -/
@[simp]
theorem prismMapOCLeft_relHomologyClass (b d : ℤ) (hbd : b ≤ d) (p : ℕ) {z : PrismChain K R p}
    {h₁ : prismInterlevel K R (-1) (b - 1) ≤ prismInterlevel K R (-1) d}
    (hz : ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) d)
      (prismInterlevel K R (-1) (b - 1)) p z) :
    (prismMapOCLeft K R b d hbd p).hom (ChainSubcomplex.relHomologyClass h₁ hz) =
      ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R le_rfl hbd)
        ((ChainSubcomplex.isRelCycle_iff _ _ _ _).2
          ⟨hz.mem, fun q ↦ prismInterlevel_mono K R le_rfl (by omega) q (hz.d_mem q)⟩) := by
  rw [prismMapOCLeft_def, ChainSubcomplex.relHomologyMap_relHomologyClass]

/-- Right incoming inclusion map `H_p(K̄(b, d - 1]) ⟶ H_p(K̄(b, d])`. -/
def prismMapOCRight (b d : ℤ) (hbd : b < d) (p : ℕ) :
    prismHomologyOC K R b (d - 1) (by omega) p ⟶ prismHomologyOC K R b d hbd.le p :=
  ChainSubcomplex.relHomologyMap
    (prismInterlevel_mono K R le_rfl (by omega))
    (prismInterlevel_mono K R le_rfl hbd.le)
    (prismInterlevel_mono K R le_rfl (by omega))
    le_rfl
    p

/-- Definitional unfolding of `prismMapOCRight`. -/
theorem prismMapOCRight_def (b d : ℤ) (hbd : b < d) (p : ℕ) :
    prismMapOCRight K R b d hbd p =
      ChainSubcomplex.relHomologyMap
        (prismInterlevel_mono K R le_rfl (by omega))
        (prismInterlevel_mono K R le_rfl hbd.le)
        (prismInterlevel_mono K R le_rfl (by omega))
        le_rfl
        p := by
  rw [prismMapOCRight]

/-- Action of `prismMapOCRight` on a relative homology class. -/
@[simp]
theorem prismMapOCRight_relHomologyClass (b d : ℤ) (hbd : b < d) (p : ℕ) {z : PrismChain K R p}
    {h₁ : prismInterlevel K R (-1) b ≤ prismInterlevel K R (-1) (d - 1)}
    (hz : ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) (d - 1))
      (prismInterlevel K R (-1) b) p z) :
    (prismMapOCRight K R b d hbd p).hom (ChainSubcomplex.relHomologyClass h₁ hz) =
      ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R le_rfl hbd.le)
        ((ChainSubcomplex.isRelCycle_iff _ _ _ _).2
          ⟨prismInterlevel_mono K R le_rfl (by omega) p hz.mem, fun q ↦ hz.d_mem q⟩) := by
  rw [prismMapOCRight_def, ChainSubcomplex.relHomologyMap_relHomologyClass]

/-- Left incoming inclusion map `H_p(K̄[b + 1, d)) ⟶ H_p(K̄[b, d))`. -/
def prismMapCOLeft (b d : ℤ) (hbd : b < d) (p : ℕ) :
    prismHomologyCO K R (b + 1) d (by omega) p ⟶ prismHomologyCO K R b d hbd.le p :=
  ChainSubcomplex.relHomologyMap
    (prismInterlevel_mono K R (by omega) le_rfl)
    (prismInterlevel_mono K R hbd.le le_rfl)
    (prismInterlevel_mono K R (by omega) le_rfl)
    le_rfl
    p

/-- Definitional unfolding of `prismMapCOLeft`. -/
theorem prismMapCOLeft_def (b d : ℤ) (hbd : b < d) (p : ℕ) :
    prismMapCOLeft K R b d hbd p =
      ChainSubcomplex.relHomologyMap
        (prismInterlevel_mono K R (by omega) le_rfl)
        (prismInterlevel_mono K R hbd.le le_rfl)
        (prismInterlevel_mono K R (by omega) le_rfl)
        le_rfl
        p := by
  rw [prismMapCOLeft]

/-- Action of `prismMapCOLeft` on a relative homology class. -/
@[simp]
theorem prismMapCOLeft_relHomologyClass (b d : ℤ) (hbd : b < d) (p : ℕ) {z : PrismChain K R p}
    {h₁ : prismInterlevel K R d ((K.length : ℤ) + 1) ≤
      prismInterlevel K R (b + 1) ((K.length : ℤ) + 1)}
    (hz : ChainSubcomplex.IsRelCycle (prismInterlevel K R (b + 1) ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) p z) :
    (prismMapCOLeft K R b d hbd p).hom (ChainSubcomplex.relHomologyClass h₁ hz) =
      ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R hbd.le le_rfl)
        ((ChainSubcomplex.isRelCycle_iff _ _ _ _).2
          ⟨prismInterlevel_mono K R (by omega) le_rfl p hz.mem, fun q ↦ hz.d_mem q⟩) := by
  rw [prismMapCOLeft_def, ChainSubcomplex.relHomologyMap_relHomologyClass]

/-- Right incoming inclusion map `H_p(K̄[b, d + 1)) ⟶ H_p(K̄[b, d))`. -/
def prismMapCORight (b d : ℤ) (hbd : b ≤ d) (p : ℕ) :
    prismHomologyCO K R b (d + 1) (by omega) p ⟶ prismHomologyCO K R b d hbd p :=
  ChainSubcomplex.relHomologyMap
    (prismInterlevel_mono K R (by omega) le_rfl)
    (prismInterlevel_mono K R hbd le_rfl)
    le_rfl
    (prismInterlevel_mono K R (by omega) le_rfl)
    p

/-- Definitional unfolding of `prismMapCORight`. -/
theorem prismMapCORight_def (b d : ℤ) (hbd : b ≤ d) (p : ℕ) :
    prismMapCORight K R b d hbd p =
      ChainSubcomplex.relHomologyMap
        (prismInterlevel_mono K R (by omega) le_rfl)
        (prismInterlevel_mono K R hbd le_rfl)
        le_rfl
        (prismInterlevel_mono K R (by omega) le_rfl)
        p := by
  rw [prismMapCORight]

/-- Action of `prismMapCORight` on a relative homology class. -/
@[simp]
theorem prismMapCORight_relHomologyClass (b d : ℤ) (hbd : b ≤ d) (p : ℕ) {z : PrismChain K R p}
    {h₁ : prismInterlevel K R (d + 1) ((K.length : ℤ) + 1) ≤
      prismInterlevel K R b ((K.length : ℤ) + 1)}
    (hz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R (d + 1) ((K.length : ℤ) + 1)) p z) :
    (prismMapCORight K R b d hbd p).hom (ChainSubcomplex.relHomologyClass h₁ hz) =
      ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R hbd le_rfl)
        ((ChainSubcomplex.isRelCycle_iff _ _ _ _).2
          ⟨hz.mem, fun q ↦ prismInterlevel_mono K R (by omega) le_rfl q (hz.d_mem q)⟩) := by
  rw [prismMapCORight_def, ChainSubcomplex.relHomologyMap_relHomologyClass]

/-- Left incoming inclusion map `H_p(K̄[b + 1, d]) ⟶ H_p(K̄[b, d])`. -/
def prismMapCCLeft (b d : ℤ) (p : ℕ) :
    prismHomologyCC K R (b + 1) d p ⟶ prismHomologyCC K R b d p :=
  ChainSubcomplex.relHomologyMap
    bot_le
    bot_le
    (prismInterlevel_mono K R (by omega) le_rfl)
    le_rfl
    p

/-- Definitional unfolding of `prismMapCCLeft`. -/
theorem prismMapCCLeft_def (b d : ℤ) (p : ℕ) :
    prismMapCCLeft K R b d p =
      ChainSubcomplex.relHomologyMap
        bot_le
        bot_le
        (prismInterlevel_mono K R (by omega) le_rfl)
        le_rfl
        p := by
  rw [prismMapCCLeft]

/-- Action of `prismMapCCLeft` on an absolute homology class. -/
@[simp]
theorem prismMapCCLeft_relHomologyClass (b d : ℤ) (p : ℕ) {z : PrismChain K R p}
    {h₁ : ⊥ ≤ prismInterlevel K R (b + 1) d}
    (hz : ChainSubcomplex.IsRelCycle (prismInterlevel K R (b + 1) d) ⊥ p z) :
    (prismMapCCLeft K R b d p).hom (ChainSubcomplex.relHomologyClass h₁ hz) =
      ChainSubcomplex.relHomologyClass bot_le
        ((ChainSubcomplex.isRelCycle_iff _ _ _ _).2
          ⟨prismInterlevel_mono K R (by omega) le_rfl p hz.mem, fun q ↦ hz.d_mem q⟩) := by
  rw [prismMapCCLeft_def, ChainSubcomplex.relHomologyMap_relHomologyClass]

/-- Right incoming inclusion map `H_p(K̄[b, d - 1]) ⟶ H_p(K̄[b, d])`. -/
def prismMapCCRight (b d : ℤ) (p : ℕ) :
    prismHomologyCC K R b (d - 1) p ⟶ prismHomologyCC K R b d p :=
  ChainSubcomplex.relHomologyMap
    bot_le
    bot_le
    (prismInterlevel_mono K R le_rfl (by omega))
    le_rfl
    p

/-- Definitional unfolding of `prismMapCCRight`. -/
theorem prismMapCCRight_def (b d : ℤ) (p : ℕ) :
    prismMapCCRight K R b d p =
      ChainSubcomplex.relHomologyMap
        bot_le
        bot_le
        (prismInterlevel_mono K R le_rfl (by omega))
        le_rfl
        p := by
  rw [prismMapCCRight]

/-- Action of `prismMapCCRight` on an absolute homology class. -/
@[simp]
theorem prismMapCCRight_relHomologyClass (b d : ℤ) (p : ℕ) {z : PrismChain K R p}
    {h₁ : ⊥ ≤ prismInterlevel K R b (d - 1)}
    (hz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b (d - 1)) ⊥ p z) :
    (prismMapCCRight K R b d p).hom (ChainSubcomplex.relHomologyClass h₁ hz) =
      ChainSubcomplex.relHomologyClass bot_le
        ((ChainSubcomplex.isRelCycle_iff _ _ _ _).2
          ⟨prismInterlevel_mono K R le_rfl (by omega) p hz.mem, fun q ↦ hz.d_mem q⟩) := by
  rw [prismMapCCRight_def, ChainSubcomplex.relHomologyMap_relHomologyClass]

/-- Left incoming inclusion map `H_p(K̄(b - 1, d)) ⟶ H_p(K̄(b, d))`. -/
def prismMapOOLeft (b d : ℤ) (p : ℕ) :
    prismHomologyOO K R (b - 1) d p ⟶ prismHomologyOO K R b d p :=
  ChainSubcomplex.relHomologyMap
    le_top
    le_top
    le_rfl
    (sup_le_sup_right (prismInterlevel_mono K R le_rfl (by omega)) _)
    p

/-- Definitional unfolding of `prismMapOOLeft`. -/
theorem prismMapOOLeft_def (b d : ℤ) (p : ℕ) :
    prismMapOOLeft K R b d p =
      ChainSubcomplex.relHomologyMap
        le_top
        le_top
        le_rfl
        (sup_le_sup_right (prismInterlevel_mono K R le_rfl (by omega)) _)
        p := by
  rw [prismMapOOLeft]

/-- Action of `prismMapOOLeft` on a relative homology class. -/
@[simp]
theorem prismMapOOLeft_relHomologyClass (b d : ℤ) (p : ℕ) {z : PrismChain K R p}
    {h₁ : prismInterlevel K R (-1) (b - 1) ⊔ prismInterlevel K R d ((K.length : ℤ) + 1) ≤ ⊤}
    (hz : ChainSubcomplex.IsRelCycle ⊤
      (prismInterlevel K R (-1) (b - 1) ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) p z) :
    (prismMapOOLeft K R b d p).hom (ChainSubcomplex.relHomologyClass h₁ hz) =
      ChainSubcomplex.relHomologyClass le_top
        ((ChainSubcomplex.isRelCycle_iff _ _ _ _).2
          ⟨hz.mem, fun q ↦
            sup_le_sup_right (prismInterlevel_mono K R le_rfl (by omega)) _ q (hz.d_mem q)⟩) := by
  rw [prismMapOOLeft_def, ChainSubcomplex.relHomologyMap_relHomologyClass]

/-- Right incoming inclusion map `H_p(K̄(b, d + 1)) ⟶ H_p(K̄(b, d))`. -/
def prismMapOORight (b d : ℤ) (p : ℕ) :
    prismHomologyOO K R b (d + 1) p ⟶ prismHomologyOO K R b d p :=
  ChainSubcomplex.relHomologyMap
    le_top
    le_top
    le_rfl
    (sup_le_sup_left (prismInterlevel_mono K R (by omega) le_rfl) _)
    p

/-- Definitional unfolding of `prismMapOORight`. -/
theorem prismMapOORight_def (b d : ℤ) (p : ℕ) :
    prismMapOORight K R b d p =
      ChainSubcomplex.relHomologyMap
        le_top
        le_top
        le_rfl
        (sup_le_sup_left (prismInterlevel_mono K R (by omega) le_rfl) _)
        p := by
  rw [prismMapOORight]

/-- Action of `prismMapOORight` on a relative homology class. -/
@[simp]
theorem prismMapOORight_relHomologyClass (b d : ℤ) (p : ℕ) {z : PrismChain K R p}
    {h₁ : prismInterlevel K R (-1) b ⊔ prismInterlevel K R (d + 1) ((K.length : ℤ) + 1) ≤ ⊤}
    (hz : ChainSubcomplex.IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R (d + 1) ((K.length : ℤ) + 1)) p z) :
    (prismMapOORight K R b d p).hom (ChainSubcomplex.relHomologyClass h₁ hz) =
      ChainSubcomplex.relHomologyClass le_top
        ((ChainSubcomplex.isRelCycle_iff _ _ _ _).2
          ⟨hz.mem, fun q ↦
            sup_le_sup_left (prismInterlevel_mono K R (by omega) le_rfl) _ q (hz.d_mem q)⟩) := by
  rw [prismMapOORight_def, ChainSubcomplex.relHomologyMap_relHomologyClass]

/-- Predicate that a class in `H_p(K̄(b, d])` lies outside the images of both incoming inclusion
maps (`b - 1` on the left and `d - 1` on the right). -/
def IsApexClassOC (b d : ℤ) (hbd : b < d) (p : ℕ) (x : prismHomologyOC K R b d hbd.le p) :
    Prop :=
  x ∉ LinearMap.range (prismMapOCLeft K R b d hbd.le p).hom ∧
    x ∉ LinearMap.range (prismMapOCRight K R b d hbd p).hom

/-- Characterization of `IsApexClassOC`. -/
@[simp, grind =]
theorem isApexClassOC_iff (b d : ℤ) (hbd : b < d) (p : ℕ)
    (x : prismHomologyOC K R b d hbd.le p) :
    IsApexClassOC K R b d hbd p x ↔
      x ∉ LinearMap.range (prismMapOCLeft K R b d hbd.le p).hom ∧
        x ∉ LinearMap.range (prismMapOCRight K R b d hbd p).hom := by
  rw [IsApexClassOC]

/-- Predicate that a class in `H_p(K̄[b, d))` lies outside the images of both incoming inclusion
maps (`b + 1` on the left and `d + 1` on the right). -/
def IsApexClassCO (b d : ℤ) (hbd : b < d) (p : ℕ) (x : prismHomologyCO K R b d hbd.le p) :
    Prop :=
  x ∉ LinearMap.range (prismMapCOLeft K R b d hbd p).hom ∧
    x ∉ LinearMap.range (prismMapCORight K R b d hbd.le p).hom

/-- Characterization of `IsApexClassCO`. -/
@[simp, grind =]
theorem isApexClassCO_iff (b d : ℤ) (hbd : b < d) (p : ℕ)
    (x : prismHomologyCO K R b d hbd.le p) :
    IsApexClassCO K R b d hbd p x ↔
      x ∉ LinearMap.range (prismMapCOLeft K R b d hbd p).hom ∧
        x ∉ LinearMap.range (prismMapCORight K R b d hbd.le p).hom := by
  rw [IsApexClassCO]

/-- Predicate that a class in `H_p(K̄[b, d])` lies outside the images of both incoming inclusion
maps (`b + 1` on the left and `d - 1` on the right). -/
def IsApexClassCC (b d : ℤ) (p : ℕ) (x : prismHomologyCC K R b d p) : Prop :=
  x ∉ LinearMap.range (prismMapCCLeft K R b d p).hom ∧
    x ∉ LinearMap.range (prismMapCCRight K R b d p).hom

/-- Characterization of `IsApexClassCC`. -/
@[simp, grind =]
theorem isApexClassCC_iff (b d : ℤ) (p : ℕ) (x : prismHomologyCC K R b d p) :
    IsApexClassCC K R b d p x ↔
      x ∉ LinearMap.range (prismMapCCLeft K R b d p).hom ∧
        x ∉ LinearMap.range (prismMapCCRight K R b d p).hom := by
  rw [IsApexClassCC]

/-- Predicate that a class in `H_p(K̄(b, d))` lies outside the images of both incoming inclusion
maps (`b - 1` on the left and `d + 1` on the right). -/
def IsApexClassOO (b d : ℤ) (p : ℕ) (x : prismHomologyOO K R b d p) : Prop :=
  x ∉ LinearMap.range (prismMapOOLeft K R b d p).hom ∧
    x ∉ LinearMap.range (prismMapOORight K R b d p).hom

/-- Characterization of `IsApexClassOO`. -/
@[simp, grind =]
theorem isApexClassOO_iff (b d : ℤ) (p : ℕ) (x : prismHomologyOO K R b d p) :
    IsApexClassOO K R b d p x ↔
      x ∉ LinearMap.range (prismMapOOLeft K R b d p).hom ∧
        x ∉ LinearMap.range (prismMapOORight K R b d p).hom := by
  rw [IsApexClassOO]

/-- Predicate that a prism chain `pz` is a relative `p`-cycle in `K̄(b, d]` whose homology
class is an apex class. -/
def IsApexRepOC (b d : ℤ) (hbd : b < d) (p : ℕ) (pz : PrismChain K R p) : Prop :=
  ∃ hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) d)
      (prismInterlevel K R (-1) b) p pz,
    IsApexClassOC K R b d hbd p
      (ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R le_rfl hbd.le) hpz)

/-- Characterization of `IsApexRepOC`. -/
@[simp, grind =]
theorem isApexRepOC_iff (b d : ℤ) (hbd : b < d) (p : ℕ) (pz : PrismChain K R p) :
    IsApexRepOC K R b d hbd p pz ↔
      ∃ hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) d)
          (prismInterlevel K R (-1) b) p pz,
        IsApexClassOC K R b d hbd p
          (ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R le_rfl hbd.le) hpz) := by
  rw [IsApexRepOC]

/-- Predicate that a prism chain `pz` is a relative `p`-cycle in `K̄[b, d)` whose homology
class is an apex class. -/
def IsApexRepCO (b d : ℤ) (hbd : b < d) (p : ℕ) (pz : PrismChain K R p) : Prop :=
  ∃ hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) p pz,
    IsApexClassCO K R b d hbd p
      (ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R hbd.le le_rfl) hpz)

/-- Characterization of `IsApexRepCO`. -/
@[simp, grind =]
theorem isApexRepCO_iff (b d : ℤ) (hbd : b < d) (p : ℕ) (pz : PrismChain K R p) :
    IsApexRepCO K R b d hbd p pz ↔
      ∃ hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
          (prismInterlevel K R d ((K.length : ℤ) + 1)) p pz,
        IsApexClassCO K R b d hbd p
          (ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R hbd.le le_rfl) hpz) := by
  rw [IsApexRepCO]

/-- Predicate that a prism chain `pz` is an absolute `p`-cycle in `K̄[b, d]` whose homology
class is an apex class. -/
def IsApexRepCC (b d : ℤ) (p : ℕ) (pz : PrismChain K R p) : Prop :=
  ∃ hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b d) ⊥ p pz,
    IsApexClassCC K R b d p (ChainSubcomplex.relHomologyClass bot_le hpz)

/-- Characterization of `IsApexRepCC`. -/
@[simp, grind =]
theorem isApexRepCC_iff (b d : ℤ) (p : ℕ) (pz : PrismChain K R p) :
    IsApexRepCC K R b d p pz ↔
      ∃ hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b d) ⊥ p pz,
        IsApexClassCC K R b d p (ChainSubcomplex.relHomologyClass bot_le hpz) := by
  rw [IsApexRepCC]

/-- Predicate that a prism chain `pz` is a relative `p`-cycle in `K̄(b, d)` whose homology
class is an apex class. -/
def IsApexRepOO (b d : ℤ) (p : ℕ) (pz : PrismChain K R p) : Prop :=
  ∃ hpz : ChainSubcomplex.IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) p pz,
    IsApexClassOO K R b d p (ChainSubcomplex.relHomologyClass le_top hpz)

/-- Characterization of `IsApexRepOO`. -/
@[simp, grind =]
theorem isApexRepOO_iff (b d : ℤ) (p : ℕ) (pz : PrismChain K R p) :
    IsApexRepOO K R b d p pz ↔
      ∃ hpz : ChainSubcomplex.IsRelCycle ⊤
          (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) p pz,
        IsApexClassOO K R b d p (ChainSubcomplex.relHomologyClass le_top hpz) := by
  rw [IsApexRepOO]

end

section
variable {K : ZigzagDeltaComplex.{u}} {R : Type v} [Ring R]

/-- Extract the relative-cycle witness from `IsApexRepOC`. -/
theorem IsApexRepOC.isRelCycle {b d : ℤ} {hbd : b < d} {p : ℕ} {pz : PrismChain K R p}
    (h : IsApexRepOC K R b d hbd p pz) :
    ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) d) (prismInterlevel K R (-1) b) p pz :=
  ((isApexRepOC_iff K R b d hbd p pz).1 h).1

/-- Extract the apex-class property from `IsApexRepOC`. -/
theorem IsApexRepOC.isApexClass {b d : ℤ} {hbd : b < d} {p : ℕ} {pz : PrismChain K R p}
    (h : IsApexRepOC K R b d hbd p pz)
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) d)
      (prismInterlevel K R (-1) b) p pz := h.isRelCycle) :
    IsApexClassOC K R b d hbd p
      (ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R le_rfl hbd.le) hpz) :=
  ((isApexRepOC_iff K R b d hbd p pz).1 h).2

/-- Extract the relative-cycle witness from `IsApexRepCO`. -/
theorem IsApexRepCO.isRelCycle {b d : ℤ} {hbd : b < d} {p : ℕ} {pz : PrismChain K R p}
    (h : IsApexRepCO K R b d hbd p pz) :
    ChainSubcomplex.IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) p pz :=
  ((isApexRepCO_iff K R b d hbd p pz).1 h).1

/-- Extract the apex-class property from `IsApexRepCO`. -/
theorem IsApexRepCO.isApexClass {b d : ℤ} {hbd : b < d} {p : ℕ} {pz : PrismChain K R p}
    (h : IsApexRepCO K R b d hbd p pz)
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) p pz := h.isRelCycle) :
    IsApexClassCO K R b d hbd p
      (ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R hbd.le le_rfl) hpz) :=
  ((isApexRepCO_iff K R b d hbd p pz).1 h).2

/-- Extract the absolute-cycle witness from `IsApexRepCC`. -/
theorem IsApexRepCC.isRelCycle {b d : ℤ} {p : ℕ} {pz : PrismChain K R p}
    (h : IsApexRepCC K R b d p pz) :
    ChainSubcomplex.IsRelCycle (prismInterlevel K R b d) ⊥ p pz :=
  ((isApexRepCC_iff K R b d p pz).1 h).1

/-- Extract the apex-class property from `IsApexRepCC`. -/
theorem IsApexRepCC.isApexClass {b d : ℤ} {p : ℕ} {pz : PrismChain K R p}
    (h : IsApexRepCC K R b d p pz)
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b d) ⊥ p pz := h.isRelCycle) :
    IsApexClassCC K R b d p (ChainSubcomplex.relHomologyClass bot_le hpz) :=
  ((isApexRepCC_iff K R b d p pz).1 h).2

/-- Extract the relative-cycle witness from `IsApexRepOO`. -/
theorem IsApexRepOO.isRelCycle {b d : ℤ} {p : ℕ} {pz : PrismChain K R p}
    (h : IsApexRepOO K R b d p pz) :
    ChainSubcomplex.IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) p pz :=
  ((isApexRepOO_iff K R b d p pz).1 h).1

/-- Extract the apex-class property from `IsApexRepOO`. -/
theorem IsApexRepOO.isApexClass {b d : ℤ} {p : ℕ} {pz : PrismChain K R p}
    (h : IsApexRepOO K R b d p pz)
    (hpz : ChainSubcomplex.IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) p pz :=
        h.isRelCycle) :
    IsApexClassOO K R b d p (ChainSubcomplex.relHomologyClass le_top hpz) :=
  ((isApexRepOO_iff K R b d p pz).1 h).2

end

section
variable (K : ZigzagDeltaComplex.{u}) (R : Type v) [Ring R]

/-! ### Private Helpers: Support and Boundary Vanishing on Endpoint Cells -/

private theorem apply_eq_zero_of_mem_prismInterlevel {a b : ℤ} {p : ℕ} {x : PrismChain K R p}
    (hx : x ∈ (prismInterlevel K R a b).level p) {c₀ : PrismCell K p}
    (hc₀ : ¬ (a ≤ c₀.timeMin ∧ c₀.timeMax ≤ b)) : x c₀ = 0 := by
  rw [prismInterlevel_level, Finsupp.mem_supported] at hx
  exact Finsupp.notMem_support_iff.mp fun hmem ↦ hc₀ (hx hmem)

private theorem finset_sum_apply {α : Type*} {p : ℕ} (s : Finset α)
    (f : α → PrismChain K R p) (c₀ : PrismCell K p) :
    (∑ a ∈ s, f a) c₀ = ∑ a ∈ s, f a c₀ :=
  map_sum (Finsupp.lapply (R := R) c₀) f s

private theorem prismBoundary_apply_eq_zero_of_supported {q : ℕ}
    {S : Set (PrismCell K (q + 1))} {β : PrismChain K R (q + 1)}
    (hβ : β ∈ Finsupp.supported R R S) {c₀ : PrismCell K q}
    (hcell : ∀ c ∈ S, prismBoundaryCell K R q c c₀ = 0) :
    prismBoundary K R q β c₀ = 0 := by
  rw [prismBoundary_def, Finsupp.linearCombination_apply, Finsupp.sum, finset_sum_apply]
  exact Finset.sum_eq_zero fun c hc ↦ by rw [Finsupp.smul_apply, hcell c (hβ hc), smul_zero]

private theorem prismBoundaryCell_apply_vert_eq_zero_of_minTime_eq (d : ℤ) (q : ℕ)
    (c : PrismCell K (q + 1)) (hc : c.timeMax ≤ d) (τ : K.Simplex q) (hτeq : K.minTime τ = d)
    (hmin : K.minTime τ ≤ d) (hmax : d ≤ K.maxTime τ) :
    prismBoundaryCell K R q c (PrismCell.vert τ d hmin hmax) = 0 := by
  cases c with
  | vert σ t h1 h2 =>
      simp only [PrismCell.timeMax_vert] at hc
      rw [prismBoundaryCell_vert, finset_sum_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne ?_, smul_zero]
      intro heq
      cases heq
      have hlt := K.face_minTime_lt r σ
      omega
  | horiz σ k h1 h2 =>
      simp only [PrismCell.timeMax_horiz] at hc
      have hsingle1 : Finsupp.single (PrismCell.vert σ (k + 1) (by omega) h2) (1 : R)
          (PrismCell.vert τ d hmin hmax) = 0 := by
        refine Finsupp.single_eq_of_ne fun heq ↦ ?_
        cases heq
        omega
      have hsingle2 : Finsupp.single (PrismCell.vert σ k h1 (by omega)) (1 : R)
          (PrismCell.vert τ d hmin hmax) = 0 := by
        refine Finsupp.single_eq_of_ne fun heq ↦ ?_
        cases heq
        omega
      cases q with
      | zero =>
          rw [prismBoundaryCell_horiz_zero, Finsupp.sub_apply, hsingle1, hsingle2, sub_zero]
      | succ m =>
          rw [prismBoundaryCell_horiz_succ, Finsupp.sub_apply, Finsupp.sub_apply, hsingle1,
            hsingle2, sub_zero, finset_sum_apply]
          have hsum : (∑ r : Fin (m + 2), ((-1 : R) ^ (r : ℕ) •
              Finsupp.single (PrismCell.horiz (SemiSimplicialSet.face K.complex r σ) k
                ((K.face_minTime_le r σ).trans h1) (h2.trans (K.face_maxTime_ge r σ))) (1 : R))
                (PrismCell.vert τ d hmin hmax)) = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (by intro h; cases h), smul_zero]
          rw [hsum, sub_zero]

private theorem prismBoundaryCell_apply_vert_eq_zero_of_maxTime_eq (b : ℤ) (q : ℕ)
    (c : PrismCell K (q + 1)) (hc : b ≤ c.timeMin) (σ : K.Simplex q) (hσeq : K.maxTime σ = b)
    (hmin : K.minTime σ ≤ b) (hmax : b ≤ K.maxTime σ) :
    prismBoundaryCell K R q c (PrismCell.vert σ b hmin hmax) = 0 := by
  cases c with
  | vert τ t h1 h2 =>
      simp only [PrismCell.timeMin_vert] at hc
      rw [prismBoundaryCell_vert, finset_sum_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne ?_, smul_zero]
      intro heq
      cases heq
      have hlt := K.face_maxTime_lt r τ
      omega
  | horiz τ k h1 h2 =>
      simp only [PrismCell.timeMin_horiz] at hc
      have hsingle1 : Finsupp.single (PrismCell.vert τ (k + 1) (by omega) h2) (1 : R)
          (PrismCell.vert σ b hmin hmax) = 0 := by
        refine Finsupp.single_eq_of_ne fun heq ↦ ?_
        cases heq
        omega
      have hsingle2 : Finsupp.single (PrismCell.vert τ k h1 (by omega)) (1 : R)
          (PrismCell.vert σ b hmin hmax) = 0 := by
        refine Finsupp.single_eq_of_ne fun heq ↦ ?_
        cases heq
        omega
      cases q with
      | zero =>
          rw [prismBoundaryCell_horiz_zero, Finsupp.sub_apply, hsingle1, hsingle2, sub_zero]
      | succ m =>
          rw [prismBoundaryCell_horiz_succ, Finsupp.sub_apply, Finsupp.sub_apply, hsingle1,
            hsingle2, sub_zero, finset_sum_apply]
          have hsum : (∑ r : Fin (m + 2), ((-1 : R) ^ (r : ℕ) •
              Finsupp.single (PrismCell.horiz (SemiSimplicialSet.face K.complex r τ) k
                ((K.face_minTime_le r τ).trans h1) (h2.trans (K.face_maxTime_ge r τ))) (1 : R))
                (PrismCell.vert σ b hmin hmax)) = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (by intro h; cases h), smul_zero]
          rw [hsum, sub_zero]

private theorem prismBoundary_apply_vert_eq_zero_of_timeMax_le {a d : ℤ} {q : ℕ}
    {β : PrismChain K R (q + 1)} (hβ : β ∈ (prismInterlevel K R a d).level (q + 1))
    {τ : K.Simplex q} (hτeq : K.minTime τ = d) {hmin : K.minTime τ ≤ d}
    {hmax : d ≤ K.maxTime τ} :
    prismBoundary K R q β (PrismCell.vert τ d hmin hmax) = 0 := by
  rw [prismInterlevel_level] at hβ
  exact prismBoundary_apply_eq_zero_of_supported K R hβ fun c hc ↦
    prismBoundaryCell_apply_vert_eq_zero_of_minTime_eq K R d q c hc.2 τ hτeq hmin hmax

private theorem prismBoundary_apply_vert_eq_zero_of_le_timeMin {b d : ℤ} {q : ℕ}
    {β : PrismChain K R (q + 1)} (hβ : β ∈ (prismInterlevel K R b d).level (q + 1))
    {σ : K.Simplex q} (hσeq : K.maxTime σ = b) {hmin : K.minTime σ ≤ b}
    {hmax : b ≤ K.maxTime σ} :
    prismBoundary K R q β (PrismCell.vert σ b hmin hmax) = 0 := by
  rw [prismInterlevel_level] at hβ
  exact prismBoundary_apply_eq_zero_of_supported K R hβ fun c hc ↦
    prismBoundaryCell_apply_vert_eq_zero_of_maxTime_eq K R b q c hc.1 σ hσeq hmin hmax

/-! ### 2. Closed-Endpoint Lemma (`clm:closed-endpoint`) -/

/-- Closed-endpoint obstruction in the open-closed quadrant `K̄(b, d]` (`clm:closed-endpoint`):
if a relative `p`-cycle `pz` in `K̄(b, d]` has nonzero coefficient on `τ × d` with
`K.minTime τ = d`, then `[pz]` lies outside the image of `H_p(K̄(b, d - 1]) ⟶ H_p(K̄(b, d])`. -/
theorem closed_endpoint_OC {b d : ℤ} (hbd : b < d) {p : ℕ} {pz : PrismChain K R p}
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) d)
      (prismInterlevel K R (-1) b) p pz)
    {τ : K.Simplex p} (hτeq : K.minTime τ = d) {hmin : K.minTime τ ≤ d}
    {hmax : d ≤ K.maxTime τ} (hτ : pz (PrismCell.vert τ d hmin hmax) ≠ 0) :
    ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R le_rfl hbd.le) hpz ∉
      LinearMap.range (prismMapOCRight K R b d hbd p).hom := by
  rintro ⟨y, hy⟩
  obtain ⟨α, hα, rfl⟩ := ChainSubcomplex.exists_relHomologyClass_eq
    (prismInterlevel_mono K R le_rfl (by omega : b ≤ d - 1)) p y
  rw [prismMapOCRight_relHomologyClass, ChainSubcomplex.relHomologyClass_eq_iff] at hy
  obtain ⟨β, hβ, hdiff⟩ := hy
  rw [prismChainComplex_d] at hdiff
  let c₀ : PrismCell K p := PrismCell.vert τ d hmin hmax
  have hdiff0 : (α - pz - prismBoundary K R p β) c₀ = 0 :=
    apply_eq_zero_of_mem_prismInterlevel K R hdiff
      (by simp only [c₀, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
  have hα0 : α c₀ = 0 :=
    apply_eq_zero_of_mem_prismInterlevel K R hα.mem
      (by simp only [c₀, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
  have hβ0 : prismBoundary K R p β c₀ = 0 :=
    prismBoundary_apply_vert_eq_zero_of_timeMax_le K R hβ hτeq
  rw [Finsupp.sub_apply, Finsupp.sub_apply, hα0, hβ0, zero_sub, sub_zero, neg_eq_zero] at hdiff0
  exact hτ hdiff0

/-- Closed-endpoint obstruction in the closed-open quadrant `K̄[b, d)` (`clm:closed-endpoint`):
if a relative `p`-cycle `pz` in `K̄[b, d)` has nonzero coefficient on `τ × b` with
`K.maxTime τ = b`, then `[pz]` lies outside the image of `H_p(K̄[b + 1, d)) ⟶ H_p(K̄[b, d))`. -/
theorem closed_endpoint_CO {b d : ℤ} (hbd : b < d) {p : ℕ} {pz : PrismChain K R p}
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) p pz)
    {τ : K.Simplex p} (hτeq : K.maxTime τ = b) {hmin : K.minTime τ ≤ b}
    {hmax : b ≤ K.maxTime τ} (hτ : pz (PrismCell.vert τ b hmin hmax) ≠ 0) :
    ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R hbd.le le_rfl) hpz ∉
      LinearMap.range (prismMapCOLeft K R b d hbd p).hom := by
  rintro ⟨y, hy⟩
  obtain ⟨α, hα, rfl⟩ := ChainSubcomplex.exists_relHomologyClass_eq
    (prismInterlevel_mono K R (by omega : b + 1 ≤ d) le_rfl) p y
  rw [prismMapCOLeft_relHomologyClass, ChainSubcomplex.relHomologyClass_eq_iff] at hy
  obtain ⟨β, hβ, hdiff⟩ := hy
  rw [prismChainComplex_d] at hdiff
  let c₀ : PrismCell K p := PrismCell.vert τ b hmin hmax
  have hdiff0 : (α - pz - prismBoundary K R p β) c₀ = 0 :=
    apply_eq_zero_of_mem_prismInterlevel K R hdiff
      (by simp only [c₀, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
  have hα0 : α c₀ = 0 :=
    apply_eq_zero_of_mem_prismInterlevel K R hα.mem
      (by simp only [c₀, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
  have hβ0 : prismBoundary K R p β c₀ = 0 :=
    prismBoundary_apply_vert_eq_zero_of_le_timeMin K R hβ hτeq
  rw [Finsupp.sub_apply, Finsupp.sub_apply, hα0, hβ0, zero_sub, sub_zero, neg_eq_zero] at hdiff0
  exact hτ hdiff0

/-- Closed-endpoint obstruction in the closed-closed quadrant `K̄[b, d]` (`clm:closed-endpoint`):
if an absolute `p`-cycle `pz` in `K̄[b, d]` has nonzero coefficients on `σ × b` with
`K.maxTime σ = b` and on `τ × d` with `K.minTime τ = d`, then `[pz]` lies outside the images of
both `H_p(K̄[b + 1, d]) ⟶ H_p(K̄[b, d])` and `H_p(K̄[b, d - 1]) ⟶ H_p(K̄[b, d])`. -/
theorem closed_endpoint_CC {b d : ℤ} {p : ℕ} {pz : PrismChain K R p}
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b d) ⊥ p pz)
    {σ : K.Simplex p} (hσeq : K.maxTime σ = b) {hσmin : K.minTime σ ≤ b}
    {hσmax : b ≤ K.maxTime σ} (hσ : pz (PrismCell.vert σ b hσmin hσmax) ≠ 0)
    {τ : K.Simplex p} (hτeq : K.minTime τ = d) {hτmin : K.minTime τ ≤ d}
    {hτmax : d ≤ K.maxTime τ} (hτ : pz (PrismCell.vert τ d hτmin hτmax) ≠ 0) :
    ChainSubcomplex.relHomologyClass bot_le hpz ∉ LinearMap.range (prismMapCCLeft K R b d p).hom ∧
      ChainSubcomplex.relHomologyClass bot_le hpz ∉
        LinearMap.range (prismMapCCRight K R b d p).hom := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨α, hα, rfl⟩ := ChainSubcomplex.exists_relHomologyClass_eq
      (bot_le : ⊥ ≤ prismInterlevel K R (b + 1) d) p y
    rw [prismMapCCLeft_relHomologyClass, ChainSubcomplex.relHomologyClass_eq_iff] at hy
    obtain ⟨β, hβ, hdiff⟩ := hy
    rw [ChainSubcomplex.level_bot, Submodule.mem_bot, prismChainComplex_d] at hdiff
    let c₀ : PrismCell K p := PrismCell.vert σ b hσmin hσmax
    have hdiff0 : (α - pz - prismBoundary K R p β) c₀ = 0 := congrArg (fun f ↦ f c₀) hdiff
    have hα0 : α c₀ = 0 :=
      apply_eq_zero_of_mem_prismInterlevel K R hα.mem
        (by simp only [c₀, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
    have hβ0 : prismBoundary K R p β c₀ = 0 :=
      prismBoundary_apply_vert_eq_zero_of_le_timeMin K R hβ hσeq
    rw [Finsupp.sub_apply, Finsupp.sub_apply, hα0, hβ0, zero_sub, sub_zero, neg_eq_zero] at hdiff0
    exact hσ hdiff0
  · rintro ⟨y, hy⟩
    obtain ⟨α, hα, rfl⟩ := ChainSubcomplex.exists_relHomologyClass_eq
      (bot_le : ⊥ ≤ prismInterlevel K R b (d - 1)) p y
    rw [prismMapCCRight_relHomologyClass, ChainSubcomplex.relHomologyClass_eq_iff] at hy
    obtain ⟨β, hβ, hdiff⟩ := hy
    rw [ChainSubcomplex.level_bot, Submodule.mem_bot, prismChainComplex_d] at hdiff
    let c₁ : PrismCell K p := PrismCell.vert τ d hτmin hτmax
    have hdiff0 : (α - pz - prismBoundary K R p β) c₁ = 0 := congrArg (fun f ↦ f c₁) hdiff
    have hα0 : α c₁ = 0 :=
      apply_eq_zero_of_mem_prismInterlevel K R hα.mem
        (by simp only [c₁, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
    have hβ0 : prismBoundary K R p β c₁ = 0 :=
      prismBoundary_apply_vert_eq_zero_of_timeMax_le K R hβ hτeq
    rw [Finsupp.sub_apply, Finsupp.sub_apply, hα0, hβ0, zero_sub, sub_zero, neg_eq_zero] at hdiff0
    exact hτ hdiff0

/-! ### 3. Open-Endpoint Lemma (`clm:open-endpoint`) -/

/-- Open-endpoint obstruction in the open-closed quadrant `K̄(b, d]` (`clm:open-endpoint`):
if the boundary of a relative `(q + 1)`-cycle `pz` in `K̄(b, d]` has nonzero coefficient on
`σ × b` with `K.minTime σ = b`, then `[pz]` does not lie in the image of
`H_{q+1}(K̄(b - 1, d]) ⟶ H_{q+1}(K̄(b, d])`. -/
theorem open_endpoint_OC {b d : ℤ} (hbd : b ≤ d) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) d)
      (prismInterlevel K R (-1) b) (q + 1) pz)
    {σ : K.Simplex q} (hσeq : K.minTime σ = b) {hmin : K.minTime σ ≤ b}
    {hmax : b ≤ K.maxTime σ} (hσ : (prismBoundary K R q pz) (PrismCell.vert σ b hmin hmax) ≠ 0) :
    ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R le_rfl hbd) hpz ∉
      LinearMap.range (prismMapOCLeft K R b d hbd (q + 1)).hom := by
  let A := prismInterlevel K R (-1) (b - 1)
  let B := prismInterlevel K R (-1) b
  let X := prismInterlevel K R (-1) d
  have hAB : A ≤ B := prismInterlevel_mono K R le_rfl (by omega)
  have hBX : B ≤ X := prismInterlevel_mono K R le_rfl hbd
  have hAX : A ≤ X := prismInterlevel_mono K R le_rfl (by omega)
  intro hmem
  rw [prismMapOCLeft_def] at hmem
  change ChainSubcomplex.relHomologyClass hBX hpz ∈
    LinearMap.range (ChainSubcomplex.relHomologyMap hAX hBX le_rfl hAB (q + 1)).hom at hmem
  rw [ChainSubcomplex.range_relHomologyMap_eq_ker_tripleConnecting hAB hBX hAX q,
    LinearMap.mem_ker, ChainSubcomplex.tripleConnecting_relHomologyClass,
    ChainSubcomplex.relHomologyClass_eq_zero_iff] at hmem
  obtain ⟨β, hβ, hdiff⟩ := hmem
  rw [prismChainComplex_d] at hdiff
  let c₀ : PrismCell K q := PrismCell.vert σ b hmin hmax
  have hdiff0 : (prismBoundary K R q pz - prismBoundary K R q β) c₀ = 0 :=
    apply_eq_zero_of_mem_prismInterlevel K R hdiff
      (by simp only [c₀, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
  have hβ0 : prismBoundary K R q β c₀ = 0 :=
    prismBoundary_apply_vert_eq_zero_of_timeMax_le K R hβ hσeq
  rw [Finsupp.sub_apply, hβ0, sub_zero] at hdiff0
  exact hσ hdiff0

/-- Open-endpoint obstruction in the closed-open quadrant `K̄[b, d)` (`clm:open-endpoint`):
if the boundary of a relative `(q + 1)`-cycle `pz` in `K̄[b, d)` has nonzero coefficient on
`σ × d` with `K.maxTime σ = d`, then `[pz]` does not lie in the image of
`H_{q+1}(K̄[b, d + 1)) ⟶ H_{q+1}(K̄[b, d))`. -/
theorem open_endpoint_CO {b d : ℤ} (hbd : b ≤ d) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz)
    {σ : K.Simplex q} (hσeq : K.maxTime σ = d) {hmin : K.minTime σ ≤ d}
    {hmax : d ≤ K.maxTime σ} (hσ : (prismBoundary K R q pz) (PrismCell.vert σ d hmin hmax) ≠ 0) :
    ChainSubcomplex.relHomologyClass (prismInterlevel_mono K R hbd le_rfl) hpz ∉
      LinearMap.range (prismMapCORight K R b d hbd (q + 1)).hom := by
  let A := prismInterlevel K R (d + 1) ((K.length : ℤ) + 1)
  let B := prismInterlevel K R d ((K.length : ℤ) + 1)
  let X := prismInterlevel K R b ((K.length : ℤ) + 1)
  have hAB : A ≤ B := prismInterlevel_mono K R (by omega) le_rfl
  have hBX : B ≤ X := prismInterlevel_mono K R hbd le_rfl
  have hAX : A ≤ X := prismInterlevel_mono K R (by omega) le_rfl
  intro hmem
  rw [prismMapCORight_def] at hmem
  change ChainSubcomplex.relHomologyClass hBX hpz ∈
    LinearMap.range (ChainSubcomplex.relHomologyMap hAX hBX le_rfl hAB (q + 1)).hom at hmem
  rw [ChainSubcomplex.range_relHomologyMap_eq_ker_tripleConnecting hAB hBX hAX q,
    LinearMap.mem_ker, ChainSubcomplex.tripleConnecting_relHomologyClass,
    ChainSubcomplex.relHomologyClass_eq_zero_iff] at hmem
  obtain ⟨β, hβ, hdiff⟩ := hmem
  rw [prismChainComplex_d] at hdiff
  let c₀ : PrismCell K q := PrismCell.vert σ d hmin hmax
  have hdiff0 : (prismBoundary K R q pz - prismBoundary K R q β) c₀ = 0 :=
    apply_eq_zero_of_mem_prismInterlevel K R hdiff
      (by simp only [c₀, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
  have hβ0 : prismBoundary K R q β c₀ = 0 :=
    prismBoundary_apply_vert_eq_zero_of_le_timeMin K R hβ hσeq
  rw [Finsupp.sub_apply, hβ0, sub_zero] at hdiff0
  exact hσ hdiff0

/-- Open-endpoint obstruction in the open-open quadrant `K̄(b, d)` (`clm:open-endpoint`):
if `b < d` and the boundary of a relative `(q + 1)`-cycle `pz` in `K̄(b, d)` has nonzero
coefficients on `σ × b` with `K.minTime σ = b` and on `τ × d` with `K.maxTime τ = d`, then
`[pz]` lies outside the images of both `H_{q+1}(K̄(b - 1, d)) ⟶ H_{q+1}(K̄(b, d))` and
`H_{q+1}(K̄(b, d + 1)) ⟶ H_{q+1}(K̄(b, d))`. -/
theorem open_endpoint_OO {b d : ℤ} (hbd : b < d) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : ChainSubcomplex.IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz)
    {σ : K.Simplex q} (hσeq : K.minTime σ = b) {hσmin : K.minTime σ ≤ b}
    {hσmax : b ≤ K.maxTime σ} (hσ : (prismBoundary K R q pz) (PrismCell.vert σ b hσmin hσmax) ≠ 0)
    {τ : K.Simplex q} (hτeq : K.maxTime τ = d) {hτmin : K.minTime τ ≤ d}
    {hτmax : d ≤ K.maxTime τ}
    (hτ : (prismBoundary K R q pz) (PrismCell.vert τ d hτmin hτmax) ≠ 0) :
    ChainSubcomplex.relHomologyClass le_top hpz ∉
        LinearMap.range (prismMapOOLeft K R b d (q + 1)).hom ∧
      ChainSubcomplex.relHomologyClass le_top hpz ∉
        LinearMap.range (prismMapOORight K R b d (q + 1)).hom := by
  let B := prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)
  refine ⟨?_, ?_⟩
  · let A := prismInterlevel K R (-1) (b - 1) ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)
    have hAB : A ≤ B := sup_le_sup_right (prismInterlevel_mono K R le_rfl (by omega)) _
    intro hmem
    rw [prismMapOOLeft_def] at hmem
    change ChainSubcomplex.relHomologyClass le_top hpz ∈ LinearMap.range
      (ChainSubcomplex.relHomologyMap le_top le_top le_rfl hAB (q + 1)).hom at hmem
    rw [ChainSubcomplex.range_relHomologyMap_eq_ker_tripleConnecting hAB le_top le_top q,
      LinearMap.mem_ker, ChainSubcomplex.tripleConnecting_relHomologyClass,
      ChainSubcomplex.relHomologyClass_eq_zero_iff] at hmem
    obtain ⟨β, hβ, hdiff⟩ := hmem
    rw [prismChainComplex_d, ModuleCat.hom_ofHom] at hdiff
    rcases Submodule.mem_sup.1 hβ with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
    rcases Submodule.mem_sup.1 hdiff with ⟨γ₁, hγ₁, γ₂, hγ₂, hγeq⟩
    have hdβ₂ : prismBoundary K R q β₂ ∈
        (prismInterlevel K R d ((K.length : ℤ) + 1)).level q := by
      simpa [prismChainComplex_d] using (prismInterlevel K R d ((K.length : ℤ) + 1)).d_mem q hβ₂
    let c₀ : PrismCell K q := PrismCell.vert σ b hσmin hσmax
    have hγ₁0 : γ₁ c₀ = 0 :=
      apply_eq_zero_of_mem_prismInterlevel K R hγ₁
        (by simp only [c₀, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
    have hγ₂0 : γ₂ c₀ = 0 :=
      apply_eq_zero_of_mem_prismInterlevel K R hγ₂
        (by simp only [c₀, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
    have hβ₁0 : prismBoundary K R q β₁ c₀ = 0 :=
      prismBoundary_apply_vert_eq_zero_of_timeMax_le K R hβ₁ hσeq
    have hβ₂0 : prismBoundary K R q β₂ c₀ = 0 :=
      apply_eq_zero_of_mem_prismInterlevel K R hdβ₂
        (by simp only [c₀, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
    have hval := congrArg (fun f ↦ f c₀) hγeq
    rw [Finsupp.add_apply, hγ₁0, hγ₂0, add_zero, Finsupp.sub_apply, map_add, Finsupp.add_apply,
      hβ₁0, hβ₂0, add_zero, sub_zero] at hval
    exact hσ hval.symm
  · let A := prismInterlevel K R (-1) b ⊔ prismInterlevel K R (d + 1) ((K.length : ℤ) + 1)
    have hAB : A ≤ B := sup_le_sup_left (prismInterlevel_mono K R (by omega) le_rfl) _
    intro hmem
    rw [prismMapOORight_def] at hmem
    change ChainSubcomplex.relHomologyClass le_top hpz ∈ LinearMap.range
      (ChainSubcomplex.relHomologyMap le_top le_top le_rfl hAB (q + 1)).hom at hmem
    rw [ChainSubcomplex.range_relHomologyMap_eq_ker_tripleConnecting hAB le_top le_top q,
      LinearMap.mem_ker, ChainSubcomplex.tripleConnecting_relHomologyClass,
      ChainSubcomplex.relHomologyClass_eq_zero_iff] at hmem
    obtain ⟨β, hβ, hdiff⟩ := hmem
    rw [prismChainComplex_d, ModuleCat.hom_ofHom] at hdiff
    rcases Submodule.mem_sup.1 hβ with ⟨β₁, hβ₁, β₂, hβ₂, rfl⟩
    rcases Submodule.mem_sup.1 hdiff with ⟨γ₁, hγ₁, γ₂, hγ₂, hγeq⟩
    have hdβ₁ : prismBoundary K R q β₁ ∈ (prismInterlevel K R (-1) b).level q := by
      simpa [prismChainComplex_d] using (prismInterlevel K R (-1) b).d_mem q hβ₁
    let c₁ : PrismCell K q := PrismCell.vert τ d hτmin hτmax
    have hγ₁0 : γ₁ c₁ = 0 :=
      apply_eq_zero_of_mem_prismInterlevel K R hγ₁
        (by simp only [c₁, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
    have hγ₂0 : γ₂ c₁ = 0 :=
      apply_eq_zero_of_mem_prismInterlevel K R hγ₂
        (by simp only [c₁, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
    have hβ₁0 : prismBoundary K R q β₁ c₁ = 0 :=
      apply_eq_zero_of_mem_prismInterlevel K R hdβ₁
        (by simp only [c₁, PrismCell.timeMin_vert, PrismCell.timeMax_vert]; omega)
    have hβ₂0 : prismBoundary K R q β₂ c₁ = 0 :=
      prismBoundary_apply_vert_eq_zero_of_le_timeMin K R hβ₂ hτeq
    have hval := congrArg (fun f ↦ f c₁) hγeq
    rw [Finsupp.add_apply, hγ₁0, hγ₂0, add_zero, Finsupp.sub_apply, map_add, Finsupp.add_apply,
      hβ₁0, hβ₂0, add_zero, sub_zero] at hval
    exact hτ hval.symm

/-! ### 4. Apex Representatives Theorem (`thm:apex-representatives`) -/

/-- Characterization of apex representatives in `K̄(b, d]` (`thm:apex-representatives`):
if a relative `(q + 1)`-cycle `pz` in `K̄(b, d]` contains `τ × d` with `K.minTime τ = d` and its
boundary `∂pz` contains `σ × b` with `K.minTime σ = b`, then `pz` is an apex representative in
`H_{q+1}(K̄(b, d])`. -/
theorem apex_representatives_OC {b d : ℤ} (hbd : b < d) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R (-1) d)
      (prismInterlevel K R (-1) b) (q + 1) pz)
    {τ : K.Simplex (q + 1)} (hτeq : K.minTime τ = d) {hτmin : K.minTime τ ≤ d}
    {hτmax : d ≤ K.maxTime τ} (hτ : pz (PrismCell.vert τ d hτmin hτmax) ≠ 0)
    {σ : K.Simplex q} (hσeq : K.minTime σ = b) {hσmin : K.minTime σ ≤ b}
    {hσmax : b ≤ K.maxTime σ}
    (hσ : (prismBoundary K R q pz) (PrismCell.vert σ b hσmin hσmax) ≠ 0) :
    IsApexRepOC K R b d hbd (q + 1) pz :=
  ⟨hpz, open_endpoint_OC K R hbd.le hpz hσeq hσ, closed_endpoint_OC K R hbd hpz hτeq hτ⟩

/-- Characterization of apex representatives in `K̄[b, d)` (`thm:apex-representatives`):
if a relative `(q + 1)`-cycle `pz` in `K̄[b, d)` contains `τ × b` with `K.maxTime τ = b` and its
boundary `∂pz` contains `σ × d` with `K.maxTime σ = d`, then `pz` is an apex representative in
`H_{q+1}(K̄[b, d))`. -/
theorem apex_representatives_CO {b d : ℤ} (hbd : b < d) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b ((K.length : ℤ) + 1))
      (prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz)
    {τ : K.Simplex (q + 1)} (hτeq : K.maxTime τ = b) {hτmin : K.minTime τ ≤ b}
    {hτmax : b ≤ K.maxTime τ} (hτ : pz (PrismCell.vert τ b hτmin hτmax) ≠ 0)
    {σ : K.Simplex q} (hσeq : K.maxTime σ = d) {hσmin : K.minTime σ ≤ d}
    {hσmax : d ≤ K.maxTime σ}
    (hσ : (prismBoundary K R q pz) (PrismCell.vert σ d hσmin hσmax) ≠ 0) :
    IsApexRepCO K R b d hbd (q + 1) pz :=
  ⟨hpz, closed_endpoint_CO K R hbd hpz hτeq hτ, open_endpoint_CO K R hbd.le hpz hσeq hσ⟩

/-- Characterization of apex representatives in `K̄[b, d]` (`thm:apex-representatives`):
if an absolute `p`-cycle `pz` in `K̄[b, d]` contains `σ × b` with `K.maxTime σ = b` and `τ × d`
with `K.minTime τ = d`, then `pz` is an apex representative in `H_p(K̄[b, d])`. -/
theorem apex_representatives_CC {b d : ℤ} {p : ℕ} {pz : PrismChain K R p}
    (hpz : ChainSubcomplex.IsRelCycle (prismInterlevel K R b d) ⊥ p pz)
    {σ : K.Simplex p} (hσeq : K.maxTime σ = b) {hσmin : K.minTime σ ≤ b}
    {hσmax : b ≤ K.maxTime σ} (hσ : pz (PrismCell.vert σ b hσmin hσmax) ≠ 0)
    {τ : K.Simplex p} (hτeq : K.minTime τ = d) {hτmin : K.minTime τ ≤ d}
    {hτmax : d ≤ K.maxTime τ} (hτ : pz (PrismCell.vert τ d hτmin hτmax) ≠ 0) :
    IsApexRepCC K R b d p pz :=
  ⟨hpz, closed_endpoint_CC K R hpz hσeq hσ hτeq hτ⟩

/-- Characterization of apex representatives in `K̄(b, d)` (`thm:apex-representatives`):
if `b < d` and the boundary `∂pz` of a relative `(q + 1)`-cycle `pz` in `K̄(b, d)` contains
`σ × b` with `K.minTime σ = b` and `τ × d` with `K.maxTime τ = d`, then `pz` is an apex
representative in `H_{q+1}(K̄(b, d))`. -/
theorem apex_representatives_OO {b d : ℤ} (hbd : b < d) {q : ℕ} {pz : PrismChain K R (q + 1)}
    (hpz : ChainSubcomplex.IsRelCycle ⊤
      (prismInterlevel K R (-1) b ⊔ prismInterlevel K R d ((K.length : ℤ) + 1)) (q + 1) pz)
    {σ : K.Simplex q} (hσeq : K.minTime σ = b) {hσmin : K.minTime σ ≤ b}
    {hσmax : b ≤ K.maxTime σ} (hσ : (prismBoundary K R q pz) (PrismCell.vert σ b hσmin hσmax) ≠ 0)
    {τ : K.Simplex q} (hτeq : K.maxTime τ = d) {hτmin : K.minTime τ ≤ d}
    {hτmax : d ≤ K.maxTime τ}
    (hτ : (prismBoundary K R q pz) (PrismCell.vert τ d hτmin hτmax) ≠ 0) :
    IsApexRepOO K R b d (q + 1) pz :=
  ⟨hpz, open_endpoint_OO K R hbd hpz hσeq hσ hτeq hτ⟩

end
end Papers.arxiv_2502_17704
end
