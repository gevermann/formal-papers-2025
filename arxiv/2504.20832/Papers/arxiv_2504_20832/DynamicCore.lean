module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.CircuitOps
public import Papers.arxiv_2504_20832.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Locality (`ActsOnlyOn`) and Lock-Step Single-Round Dynamic Gadgets (`OneRoundGadget`)

This module provides the locality and lock-step parallel composition framework for 1D dynamic
quantum circuits in Elisa Bäumer, David Sutter, and Stefan Woerner, *"Approximate Quantum Fourier
Transform in Logarithmic Depth on a Line"* (`arXiv:2504.20832`).

## Main definitions

* `ActsOnlyOn`: matrix locality predicate ensuring commutation across disjoint qubit supports.
* `OneRoundGadget`: single-measurement-round dynamic circuit gadget with bounded support,
  unitary conjugation `OneRoundGadget.conjByCircuit`, and lock-step parallel merging
  `OneRoundGadget.mergeTwo` / `OneRoundGadget.mergeList`.
* `OneRoundGadget.ImplementsExact`: Kraus proportionality on an ancilla-zero subspace.

## Main results

* `ActsOnlyOn.comm`: matrices acting on disjoint qubit sets commute.
* `OneRoundGadget.implementsUnitary_of_implementsExact`: exact Kraus proportionality implies exact
  CPTP channel equivalence `DynamicLineCircuit.ImplementsUnitary` with arbitrary reference `E`.
* `OneRoundGadget.implementsExact_mergeList`, `OneRoundGadget.implementsUnitary_mergeList`:
  parallel lock-step merging of pairwise-disjoint gadgets.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Matrix Support Locality (`ActsOnlyOn`) and Commutation -/

/-- A matrix on `W` qubits acts only on a subset `S : Finset (Fin W)` if it vanishes whenever
input and output differ outside `S`, and its non-zero entries depend only on bits inside `S`. -/
@[expose] def ActsOnlyOn {W : ℕ} (S : Finset (Fin W))
    (M : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) : Prop :=
  (∀ y x : Fin W → Bool, (∃ q, q ∉ S ∧ y q ≠ x q) → M y x = 0) ∧
  (∀ y x y' x' : Fin W → Bool,
    (∀ q ∈ S, y q = y' q ∧ x q = x' q) →
    (∀ q, q ∉ S → y q = x q) →
    (∀ q, q ∉ S → y' q = x' q) →
    M y x = M y' x')

theorem ActsOnlyOn.zero_of_ne_outside {W : ℕ} {S : Finset (Fin W)}
    {M : Matrix (Fin W → Bool) (Fin W → Bool) ℂ} (hM : ActsOnlyOn S M)
    {y x : Fin W → Bool} {q : Fin W} (hq : q ∉ S) (hne : y q ≠ x q) : M y x = 0 :=
  hM.1 y x ⟨q, hq, hne⟩

theorem ActsOnlyOn.one {W : ℕ} (S : Finset (Fin W)) :
    ActsOnlyOn S (1 : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) := by
  refine ⟨fun y x ⟨q, _, hne⟩ => ?_, fun y x y' x' hS hout hout' => ?_⟩
  · rw [Matrix.one_apply, ite_eq_right (fun h => hne (congrFun h q))]
  · have hiff : (y = x) ↔ (y' = x') := by
      constructor <;> intro h <;> funext q
      · by_cases hq : q ∈ S
        · rw [← (hS q hq).1, ← (hS q hq).2, h]
        · exact hout' q hq
      · by_cases hq : q ∈ S
        · rw [(hS q hq).1, (hS q hq).2, h]
        · exact hout q hq
    rw [Matrix.one_apply, Matrix.one_apply, if_congr hiff rfl rfl]

theorem ActsOnlyOn.mono {W : ℕ} {S₁ S₂ : Finset (Fin W)} (hsub : S₁ ⊆ S₂)
    {M : Matrix (Fin W → Bool) (Fin W → Bool) ℂ} (hM : ActsOnlyOn S₁ M) :
    ActsOnlyOn S₂ M := by
  refine ⟨fun y x ⟨q, hq, hne⟩ => hM.1 y x ⟨q, fun h => hq (hsub h), hne⟩,
    fun y x y' x' hS hout hout' => ?_⟩
  by_cases h1 : ∀ q, q ∉ S₁ → y q = x q
  · have h1' : ∀ q, q ∉ S₁ → y' q = x' q := fun q hq => by
      by_cases hq2 : q ∈ S₂
      · rw [← (hS q hq2).1, ← (hS q hq2).2]; exact h1 q hq
      · exact hout' q hq2
    exact hM.2 y x y' x' (fun q hq => hS q (hsub hq)) h1 h1'
  · push Not at h1
    obtain ⟨q, hq1, hne⟩ := h1
    have hq2 : q ∈ S₂ := by
      by_contra hq2; exact hne (hout q hq2)
    have hne' : y' q ≠ x' q := by rwa [← (hS q hq2).1, ← (hS q hq2).2]
    rw [hM.1 y x ⟨q, hq1, hne⟩, hM.1 y' x' ⟨q, hq1, hne'⟩]

theorem ActsOnlyOn.mul {W : ℕ} {S : Finset (Fin W)}
    {M₁ M₂ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ}
    (h₁ : ActsOnlyOn S M₁) (h₂ : ActsOnlyOn S M₂) :
    ActsOnlyOn S (M₁ * M₂) := by
  refine ⟨fun y x ⟨q, hq, hne⟩ => ?_, fun y x y' x' hS hout hout' => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hqz : y q = z q
    · rw [h₂.1 z x ⟨q, hq, by rwa [← hqz]⟩, mul_zero]
    · rw [h₁.1 y z ⟨q, hq, hqz⟩, zero_mul]
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    let e : (Fin W → Bool) ≃ (Fin W → Bool) :=
      { toFun := fun z q => if q ∈ S then z q else if z q = x q then x' q else !x' q
        invFun := fun z q => if q ∈ S then z q else if z q = x' q then x q else !x q
        left_inv := fun z => by
          funext q
          by_cases hq : q ∈ S
          · simp [hq]
          · simp only [hq, ↓reduceIte]
            cases z q <;> cases x q <;> cases x' q <;> decide
        right_inv := fun z => by
          funext q
          by_cases hq : q ∈ S
          · simp [hq]
          · simp only [hq, ↓reduceIte]
            cases z q <;> cases x q <;> cases x' q <;> decide }
    refine Fintype.sum_equiv e (fun z => M₁ y z * M₂ z x) (fun z' => M₁ y' z' * M₂ z' x')
      fun z => ?_
    by_cases hzx : ∀ q, q ∉ S → z q = x q
    · have hzy : ∀ q, q ∉ S → y q = z q := fun q hq => (hout q hq).trans (hzx q hq).symm
      have hez' : ∀ q, q ∉ S → e z q = x' q := fun q hq => by simp [e, hq, hzx q hq]
      have hey' : ∀ q, q ∉ S → y' q = e z q := fun q hq => (hout' q hq).trans (hez' q hq).symm
      have h1eq : M₁ y z = M₁ y' (e z) :=
        h₁.2 y z y' (e z) (fun q hq => ⟨(hS q hq).1, by simp [e, hq]⟩) hzy hey'
      have h2eq : M₂ z x = M₂ (e z) x' :=
        h₂.2 z x (e z) x' (fun q hq => ⟨by simp [e, hq], (hS q hq).2⟩) hzx hez'
      rw [h1eq, h2eq]
    · push Not at hzx
      obtain ⟨q, hq, hne⟩ := hzx
      have hne' : e z q ≠ x' q := by simp [e, hq, hne]
      rw [h₂.1 z x ⟨q, hq, hne⟩, h₂.1 (e z) x' ⟨q, hq, hne'⟩, mul_zero, mul_zero]

/-- Two matrices acting on disjoint qubit subsets commute. -/
theorem ActsOnlyOn.comm {W : ℕ} {S₁ S₂ : Finset (Fin W)} (hdisj : Disjoint S₁ S₂)
    {M₁ M₂ : Matrix (Fin W → Bool) (Fin W → Bool) ℂ}
    (h₁ : ActsOnlyOn S₁ M₁) (h₂ : ActsOnlyOn S₂ M₂) :
    M₁ * M₂ = M₂ * M₁ := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hout : ∀ q, q ∉ S₁ → q ∉ S₂ → y q = x q
  · let z₁ : Fin W → Bool := fun q => if q ∈ S₁ then x q else y q
    let z₂ : Fin W → Bool := fun q => if q ∈ S₂ then x q else y q
    rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
    · have hm1 : M₁ y z₁ = M₁ z₂ x := by
        refine h₁.2 y z₁ z₂ x (fun q hq => ?_) (fun q hq => by simp [z₁, hq]) (fun q hq => ?_)
        · have hq2 : q ∉ S₂ := Finset.disjoint_left.mp hdisj hq
          simp [z₁, z₂, hq, hq2]
        · by_cases hq2 : q ∈ S₂
          · simp [z₂, hq2]
          · simp [z₂, hq2, hout q hq hq2]
      have hm2 : M₂ z₁ x = M₂ y z₂ := by
        refine h₂.2 z₁ x y z₂ (fun q hq => ?_) (fun q hq => ?_) (fun q hq => by simp [z₂, hq])
        · have hq1 : q ∉ S₁ := Finset.disjoint_right.mp hdisj hq
          simp [z₁, z₂, hq, hq1]
        · by_cases hq1 : q ∈ S₁
          · simp [z₁, hq1]
          · simp [z₁, hq1, hout q hq1 hq]
      rw [hm1, hm2, mul_comm]
    · intro z _ hz
      by_cases h2 : ∀ q, q ∉ S₂ → y q = z q
      · by_cases h1 : ∀ q, q ∉ S₁ → z q = x q
        · exfalso; apply hz; funext q
          by_cases hq2 : q ∈ S₂
          · simp only [z₂, hq2, ↓reduceIte]
            exact h1 q (Finset.disjoint_right.mp hdisj hq2)
          · simp only [z₂, hq2, ↓reduceIte]
            exact (h2 q hq2).symm
        · push Not at h1; obtain ⟨q, hq, hne⟩ := h1; rw [h₁.1 z x ⟨q, hq, hne⟩, mul_zero]
      · push Not at h2; obtain ⟨q, hq, hne⟩ := h2; rw [h₂.1 y z ⟨q, hq, hne⟩, zero_mul]
    · simp
    · intro z _ hz
      by_cases h1 : ∀ q, q ∉ S₁ → y q = z q
      · by_cases h2 : ∀ q, q ∉ S₂ → z q = x q
        · exfalso; apply hz; funext q
          by_cases hq1 : q ∈ S₁
          · simp only [z₁, hq1, ↓reduceIte]
            exact h2 q (Finset.disjoint_left.mp hdisj hq1)
          · simp only [z₁, hq1, ↓reduceIte]
            exact (h1 q hq1).symm
        · push Not at h2; obtain ⟨q, hq, hne⟩ := h2; rw [h₂.1 z x ⟨q, hq, hne⟩, mul_zero]
      · push Not at h1; obtain ⟨q, hq, hne⟩ := h1; rw [h₁.1 y z ⟨q, hq, hne⟩, zero_mul]
    · simp
  · push Not at hout
    obtain ⟨q, hq1, hq2, hne⟩ := hout
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro z _
      by_cases hqz : y q = z q
      · rw [h₁.1 z x ⟨q, hq1, by rwa [← hqz]⟩, mul_zero]
      · rw [h₂.1 y z ⟨q, hq2, hqz⟩, zero_mul]
    · intro z _
      by_cases hqz : y q = z q
      · rw [h₂.1 z x ⟨q, hq2, by rwa [← hqz]⟩, mul_zero]
      · rw [h₁.1 y z ⟨q, hq1, hqz⟩, zero_mul]

theorem actsOnlyOn_place {W k : ℕ} {S : Finset (Fin W)} (e : Fin k ↪ Fin W)
    (he : ∀ i, e i ∈ S) (U : Gate k) :
    ActsOnlyOn S (place e U : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) := by
  classical
  refine ⟨fun y x ⟨q, hq, hne⟩ => ?_, fun y x y' x' hS hout hout' => ?_⟩
  · rw [place_apply, ite_eq_right]
    intro h
    exact hne (h q fun ⟨i, hi⟩ => hq (hi ▸ he i))
  · rw [place_apply, place_apply]
    have hiff : (∀ q, (¬∃ i, e i = q) → y q = x q) ↔ (∀ q, (¬∃ i, e i = q) → y' q = x' q) := by
      constructor <;> intro h q hnq
      · by_cases hq : q ∈ S
        · rw [← (hS q hq).1, ← (hS q hq).2]; exact h q hnq
        · exact hout' q hq
      · by_cases hq : q ∈ S
        · rw [(hS q hq).1, (hS q hq).2]; exact h q hnq
        · exact hout q hq
    rw [if_congr hiff rfl rfl]
    split_ifs
    · have hy : y ∘ e = y' ∘ e := funext fun i => (hS (e i) (he i)).1
      have hx : x ∘ e = x' ∘ e := funext fun i => (hS (e i) (he i)).2
      rw [hy, hx]
    · rfl

theorem actsOnlyOn_lineGate {W : ℕ} (g : LineGate W) :
    ActsOnlyOn g.support (g.toPlacedGate.matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) :=
  actsOnlyOn_place g.toPlacedGate.wires (fun i => (g.mem_support_iff_exists_wire _).mpr ⟨i, rfl⟩)
    g.toPlacedGate.gate

theorem actsOnlyOn_lineLayer {W : ℕ} (L : LineLayer W) :
    ActsOnlyOn L.support (L.matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) := by
  rcases L with ⟨gs, hpd⟩
  induction gs with
  | nil => rw [LineLayer.matrix_mk_nil, Submonoid.coe_one]; exact ActsOnlyOn.one _
  | cons g rest ih =>
    have hcons := List.pairwise_cons.mp hpd
    rw [LineLayer.matrix_mk_cons, Submonoid.coe_mul]
    have hsub1 : (⟨rest, hcons.2⟩ : LineLayer W).support ⊆
        (⟨g :: rest, hpd⟩ : LineLayer W).support :=
      fun q hq => by
        obtain ⟨g', hg', hqg'⟩ := (LineLayer.mem_support_iff _ q).mp hq
        exact (LineLayer.mem_support_iff _ q).mpr ⟨g', List.mem_cons_of_mem g hg', hqg'⟩
    have hsub2 : g.support ⊆ (⟨g :: rest, hpd⟩ : LineLayer W).support :=
      fun q hq => (LineLayer.mem_support_iff _ q).mpr ⟨g, List.mem_cons_self, hq⟩
    exact ActsOnlyOn.mul ((ih hcons.2).mono hsub1) ((actsOnlyOn_lineGate g).mono hsub2)

theorem actsOnlyOn_lineCircuit {W : ℕ} (C : LineCircuit W) :
    ActsOnlyOn C.support (C.matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) := by
  induction C with
  | nil => rw [LineCircuit.matrix_nil, Submonoid.coe_one]; exact ActsOnlyOn.one _
  | cons L rest ih =>
    rw [LineCircuit.matrix_cons, Submonoid.coe_mul, LineCircuit.support_cons]
    exact ActsOnlyOn.mul (ih.mono Finset.subset_union_right)
      ((actsOnlyOn_lineLayer L).mono Finset.subset_union_left)

theorem actsOnlyOn_projMatrix {W : ℕ} (M : Finset (Fin W)) (m : M → Bool) :
    ActsOnlyOn M (projMatrix M m) := by
  refine ⟨fun y x ⟨q, _, hne⟩ => ?_, fun y x y' x' hM hout hout' => ?_⟩
  · rw [projMatrix_apply, ite_eq_right (fun h => hne (congrFun h.1 q))]
  · rw [projMatrix_apply, projMatrix_apply]
    have hiff : (y = x ∧ ∀ q : M, x q.1 = m q) ↔ (y' = x' ∧ ∀ q : M, x' q.1 = m q) := by
      constructor <;> rintro ⟨hyx, hm⟩
      · refine ⟨funext fun q => ?_, fun q => (hM q.1 q.2).2 ▸ hm q⟩
        by_cases hq : q ∈ M
        · rw [← (hM q hq).1, ← (hM q hq).2, hyx]
        · exact hout' q hq
      · refine ⟨funext fun q => ?_, fun q => ((hM q.1 q.2).2).symm ▸ hm q⟩
        by_cases hq : q ∈ M
        · rw [(hM q hq).1, (hM q hq).2, hyx]
        · exact hout q hq
    exact if_congr hiff rfl rfl

theorem preservesAncZero_of_actsOnlyOn {W : ℕ} {S anc : Finset (Fin W)}
    (hdisj : Disjoint S anc) {U : unitaryGroup (Fin W → Bool) ℂ} (hU : ActsOnlyOn S U) :
    DynamicLineCircuit.PreservesAncZero anc U := by
  rw [DynamicLineCircuit.preservesAncZero_iff]
  intro y x hx ⟨a, ha, hya⟩
  exact hU.1 y x ⟨a, Finset.disjoint_right.mp hdisj ha, by rw [hya, hx a ha]; decide⟩

/-! ### Single-Round Dynamic Gadgets (`OneRoundGadget`) and Lock-Step Parallel Merging -/

/-- A single-measurement-round 1D dynamic circuit gadget with explicit bounding support `supp`. -/
structure OneRoundGadget (W : ℕ) where
  /-- Bounding support containing all unitary gates and measured qubits. -/
  supp : Finset (Fin W)
  /-- Pre-measurement nearest-neighbor unitary circuit. -/
  pre : LineCircuit W
  /-- Qubits measured in parallel. -/
  meas : Finset (Fin W)
  /-- Classically conditioned post-measurement correction circuit. -/
  corr : (meas → Bool) → LineCircuit W
  /-- Pre-measurement support lies in `supp`. -/
  hpre : pre.support ⊆ supp
  /-- Measured qubits lie in `supp`. -/
  hmeas : meas ⊆ supp
  /-- Every correction branch has support in `supp`. -/
  hcorr : ∀ m, (corr m).support ⊆ supp

namespace OneRoundGadget

/-- The Kraus operator of a `OneRoundGadget W` for measurement outcome `m`. -/
noncomputable def kraus {W : ℕ} (g : OneRoundGadget W) (m : g.meas → Bool) :
    Matrix (Fin W → Bool) (Fin W → Bool) ℂ :=
  ((g.corr m).matrix : Matrix _ _ ℂ) * projMatrix g.meas m * (g.pre.matrix : Matrix _ _ ℂ)

theorem kraus_eq {W : ℕ} (g : OneRoundGadget W) (m : g.meas → Bool) :
    g.kraus m =
      ((g.corr m).matrix : Matrix _ _ ℂ) * projMatrix g.meas m * (g.pre.matrix : Matrix _ _ ℂ) := by
  rfl

theorem actsOnlyOn_kraus {W : ℕ} (g : OneRoundGadget W) (m : g.meas → Bool) :
    ActsOnlyOn g.supp (g.kraus m) :=
  ActsOnlyOn.mul
    (ActsOnlyOn.mul ((actsOnlyOn_lineCircuit (g.corr m)).mono (g.hcorr m))
      ((actsOnlyOn_projMatrix g.meas m).mono g.hmeas))
    ((actsOnlyOn_lineCircuit g.pre).mono g.hpre)

/-- Compile a `OneRoundGadget W` into a `DynamicLineCircuit W`. -/
def toDynamic {W : ℕ} (g : OneRoundGadget W) : DynamicLineCircuit W :=
  (DynamicLineCircuit.ofLineCircuit g.pre).seq
    (.measure g.meas fun m => DynamicLineCircuit.ofLineCircuit (g.corr m))

theorem depth_toDynamic_le {W : ℕ} (g : OneRoundGadget W) {d₁ d₂ : ℕ}
    (h1 : g.pre.depth ≤ d₁) (h2 : ∀ m, (g.corr m).depth ≤ d₂) :
    g.toDynamic.depth ≤ d₁ + 1 + d₂ := by
  rw [toDynamic, DynamicLineCircuit.depth_seq, DynamicLineCircuit.depth_ofLineCircuit,
    DynamicLineCircuit.depth_measure]
  have hsup : Finset.univ.sup (fun m : g.meas → Bool =>
      (DynamicLineCircuit.ofLineCircuit (g.corr m)).depth) ≤ d₂ :=
    Finset.sup_le fun m _ => by rw [DynamicLineCircuit.depth_ofLineCircuit]; exact h2 m
  omega

/-- Exact Kraus proportionality on the `anc = |0⟩` subspace: every branch Kraus operator equals
`c m • U` on ancilla-zero inputs, with `∑ m, ‖c m‖² = 1`. -/
def ImplementsExact {W : ℕ} (g : OneRoundGadget W) (anc : Finset (Fin W))
    (U : unitaryGroup (Fin W → Bool) ℂ) : Prop :=
  ∃ c : (g.meas → Bool) → ℂ,
    (∑ m : g.meas → Bool, ‖c m‖ ^ 2 = 1) ∧
    ∀ (m : g.meas → Bool) (y x : Fin W → Bool),
      (∀ a ∈ anc, x a = false) → g.kraus m y x = c m * (U : Matrix _ _ ℂ) y x

theorem implementsExact_iff {W : ℕ} (g : OneRoundGadget W) (anc : Finset (Fin W))
    (U : unitaryGroup (Fin W → Bool) ℂ) :
    g.ImplementsExact anc U ↔
      ∃ c : (g.meas → Bool) → ℂ,
        (∑ m : g.meas → Bool, ‖c m‖ ^ 2 = 1) ∧
        ∀ (m : g.meas → Bool) (y x : Fin W → Bool),
          (∀ a ∈ anc, x a = false) → g.kraus m y x = c m * (U : Matrix _ _ ℂ) y x := by
  rfl

theorem ImplementsExact.mono {W : ℕ} {g : OneRoundGadget W} {anc₁ anc₂ : Finset (Fin W)}
    {U : unitaryGroup (Fin W → Bool) ℂ} (hsub : anc₁ ⊆ anc₂) (h : g.ImplementsExact anc₁ U) :
    g.ImplementsExact anc₂ U := by
  obtain ⟨c, hsum, hkraus⟩ := h
  exact ⟨c, hsum, fun m y x hx => hkraus m y x fun a ha => hx a (hsub ha)⟩

/-- Exact Kraus proportionality implies exact CPTP channel equivalence `ImplementsUnitary` for any
finite reference environment `E`. -/
theorem implementsUnitary_of_implementsExact {W : ℕ} {g : OneRoundGadget W}
    {anc : Finset (Fin W)} {U : unitaryGroup (Fin W → Bool) ℂ}
    (h : g.ImplementsExact anc U) :
    g.toDynamic.ImplementsUnitary anc U := by
  obtain ⟨c, hsum, hkraus⟩ := h
  rw [DynamicLineCircuit.implementsUnitary_iff]
  intro E _ _ ρ hρ
  rw [DynamicLineCircuit.supportedOnAncZero_iff] at hρ
  rw [toDynamic, DynamicLineCircuit.applyChannelExt_seq,
    DynamicLineCircuit.applyChannelExt_ofLineCircuit, DynamicLineCircuit.applyChannelExt_measure]
  simp only [DynamicLineCircuit.applyChannelExt_ofLineCircuit,
    unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst]
  have hterm : ∀ m : g.meas → Bool,
      (((g.corr m).matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)) *
        ((projMatrix g.meas m ⊗ₖ (1 : Matrix E E ℂ)) *
          (((g.pre.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
            ((g.pre.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
          (projMatrix g.meas m ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
        (((g.corr m).matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ =
      ((‖c m‖ ^ 2 : ℝ) : ℂ) •
        (((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
          ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) := by
    intro m
    have hmul : (((g.corr m).matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)) *
        (projMatrix g.meas m ⊗ₖ (1 : Matrix E E ℂ)) *
        ((g.pre.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)) =
        g.kraus m ⊗ₖ (1 : Matrix E E ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rfl
    have hconj : (((g.pre.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
        (projMatrix g.meas m ⊗ₖ (1 : Matrix E E ℂ))ᴴ *
        (((g.corr m).matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ =
        (g.kraus m ⊗ₖ (1 : Matrix E E ℂ))ᴴ := by
      rw [← hmul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hrew :
        (((g.corr m).matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)) *
          ((projMatrix g.meas m ⊗ₖ (1 : Matrix E E ℂ)) *
            (((g.pre.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
              ((g.pre.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
            (projMatrix g.meas m ⊗ₖ (1 : Matrix E E ℂ))ᴴ) *
          (((g.corr m).matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ =
        (g.kraus m ⊗ₖ (1 : Matrix E E ℂ)) * ρ * (g.kraus m ⊗ₖ (1 : Matrix E E ℂ))ᴴ := by
      calc _ = ((((g.corr m).matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)) *
                (projMatrix g.meas m ⊗ₖ (1 : Matrix E E ℂ)) *
                ((g.pre.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))) * ρ *
              (((g.pre.matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ *
                (projMatrix g.meas m ⊗ₖ (1 : Matrix E E ℂ))ᴴ *
                (((g.corr m).matrix : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) := by
                simp only [Matrix.mul_assoc]
        _ = _ := by rw [hmul, hconj]
    rw [hrew]
    ext ⟨y₁, e₁⟩ ⟨y₂, e₂⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : ∀ a ∈ anc, s.1 a = false
    · by_cases hr : ∀ a ∈ anc, r.1 a = false
      · rw [hkraus m y₁ s.1 hs, hkraus m y₂ r.1 hr]
        have hcc : c m * star (c m) = ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [star_mul]
        rw [← hcc]; ring
      · push Not at hr; obtain ⟨a, ha, hrt⟩ := hr
        rw [hρ s r (Or.inr ⟨a, ha, Bool.eq_true_of_not_eq_false hrt⟩)]; ring
    · push Not at hs; obtain ⟨a, ha, hst⟩ := hs
      rw [hρ s r (Or.inl ⟨a, ha, Bool.eq_true_of_not_eq_false hst⟩)]; ring
  calc ∑ m : g.meas → Bool, _
      = ∑ m : g.meas → Bool, ((‖c m‖ ^ 2 : ℝ) : ℂ) •
          (((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
            ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) :=
        Finset.sum_congr rfl fun m _ => hterm m
    _ = (∑ m : g.meas → Bool, ((‖c m‖ ^ 2 : ℝ) : ℂ)) • _ := by rw [← Finset.sum_smul]
    _ = _ := by rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]

/-- The trivial empty gadget (identity channel, depth `1`). -/
@[expose] def empty (W : ℕ) : OneRoundGadget W where
  supp := ∅
  pre := []
  meas := ∅
  corr := fun _ => []
  hpre := by rw [LineCircuit.support_nil]
  hmeas := Finset.Subset.refl _
  hcorr := fun _ => by rw [LineCircuit.support_nil]

theorem implementsExact_empty (W : ℕ) (anc : Finset (Fin W)) :
    (empty W).ImplementsExact anc 1 := by
  refine ⟨fun _ => 1, ?_, fun m y x _ => ?_⟩
  · change ∑ _ : ↥(∅ : Finset (Fin W)) → Bool, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · have hproj : projMatrix (empty W).meas m = 1 := by
      ext a b; rw [projMatrix_apply, Matrix.one_apply]; simp [empty]
    rw [kraus, hproj]
    simp [empty, LineCircuit.matrix_nil]

/-- Lift a purely unitary `LineCircuit W` into a measurement-free `OneRoundGadget W`. -/
@[expose] def ofLineCircuit {W : ℕ} (C : LineCircuit W) (S : Finset (Fin W))
    (hS : C.support ⊆ S) : OneRoundGadget W where
  supp := S
  pre := C
  meas := ∅
  corr := fun _ => []
  hpre := hS
  hmeas := Finset.empty_subset _
  hcorr := fun _ => by rw [LineCircuit.support_nil]; exact Finset.empty_subset _

theorem depth_pre_ofLineCircuit {W : ℕ} (C : LineCircuit W) (S : Finset (Fin W))
    (hS : C.support ⊆ S) : (ofLineCircuit C S hS).pre.depth = C.depth := by rfl

theorem depth_corr_ofLineCircuit {W : ℕ} (C : LineCircuit W) (S : Finset (Fin W))
    (hS : C.support ⊆ S) (m : (ofLineCircuit C S hS).meas → Bool) :
    ((ofLineCircuit C S hS).corr m).depth = 0 := by rfl

theorem implementsExact_ofLineCircuit {W : ℕ} (C : LineCircuit W) (S : Finset (Fin W))
    (hS : C.support ⊆ S) (anc : Finset (Fin W)) :
    (ofLineCircuit C S hS).ImplementsExact anc C.matrix := by
  refine ⟨fun _ => 1, ?_, fun m y x _ => ?_⟩
  · change ∑ _ : ↥(∅ : Finset (Fin W)) → Bool, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · have hproj : projMatrix (ofLineCircuit C S hS).meas m = 1 := by
      ext a b; rw [projMatrix_apply, Matrix.one_apply]; simp [ofLineCircuit]
    rw [kraus, hproj]
    simp [ofLineCircuit, LineCircuit.matrix_nil]

/-- Conjugate a `OneRoundGadget W` by a purely unitary `LineCircuit W` (`C` before, `C.adjoint`
after), preserving the single-measurement-round structure. -/
@[expose] noncomputable def conjByCircuit {W : ℕ} (C : LineCircuit W) (g : OneRoundGadget W)
    (S : Finset (Fin W)) (hC : C.support ⊆ S) (hg : g.supp ⊆ S) : OneRoundGadget W where
  supp := S
  pre := C ++ g.pre
  meas := g.meas
  corr := fun m => g.corr m ++ C.adjoint
  hpre := by
    rw [LineCircuit.support_append]
    exact Finset.union_subset hC (g.hpre.trans hg)
  hmeas := g.hmeas.trans hg
  hcorr := fun m => by
    rw [LineCircuit.support_append, LineCircuit.support_adjoint]
    exact Finset.union_subset ((g.hcorr m).trans hg) hC

theorem depth_pre_conjByCircuit {W : ℕ} (C : LineCircuit W) (g : OneRoundGadget W)
    (S : Finset (Fin W)) (hC : C.support ⊆ S) (hg : g.supp ⊆ S) :
    (conjByCircuit C g S hC hg).pre.depth = C.depth + g.pre.depth :=
  LineCircuit.depth_append C g.pre

theorem depth_corr_conjByCircuit {W : ℕ} (C : LineCircuit W) (g : OneRoundGadget W)
    (S : Finset (Fin W)) (hC : C.support ⊆ S) (hg : g.supp ⊆ S)
    (m : (conjByCircuit C g S hC hg).meas → Bool) :
    ((conjByCircuit C g S hC hg).corr m).depth = (g.corr m).depth + C.depth := by
  change (g.corr m ++ C.adjoint).depth = (g.corr m).depth + C.depth
  rw [LineCircuit.depth_append, LineCircuit.depth_adjoint]

theorem kraus_conjByCircuit {W : ℕ} (C : LineCircuit W) (g : OneRoundGadget W)
    (S : Finset (Fin W)) (hC : C.support ⊆ S) (hg : g.supp ⊆ S) (m : g.meas → Bool) :
    (conjByCircuit C g S hC hg).kraus m =
      (star C.matrix : Matrix _ _ ℂ) * g.kraus m * (C.matrix : Matrix _ _ ℂ) := by
  simp only [kraus, conjByCircuit, LineCircuit.matrix_append, LineCircuit.matrix_adjoint,
    Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_assoc]

theorem implementsExact_conjByCircuit {W : ℕ} {C : LineCircuit W} {g : OneRoundGadget W}
    {S anc_out anc_in : Finset (Fin W)} {U : unitaryGroup (Fin W → Bool) ℂ}
    (hC : C.support ⊆ S) (hg : g.supp ⊆ S)
    (hmap : ∀ z x : Fin W → Bool, (∀ a ∈ anc_out, x a = false) →
      (C.matrix : Matrix _ _ ℂ) z x ≠ 0 → ∀ a ∈ anc_in, z a = false)
    (h : g.ImplementsExact anc_in U) :
    (conjByCircuit C g S hC hg).ImplementsExact anc_out (star C.matrix * U * C.matrix) := by
  obtain ⟨c, hsum, hkraus⟩ := h
  refine ⟨c, hsum, fun m y x hx => ?_⟩
  let m' : g.meas → Bool := m
  have hk := kraus_conjByCircuit C g S hC hg m'
  change (conjByCircuit C g S hC hg).kraus m' y x = _
  rw [hk, Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star, Matrix.mul_apply,
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hcz : (C.matrix : Matrix _ _ ℂ) z x = 0
  · simp [hcz]
  · have hz := hmap z x hx hcz
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hkraus m' w z hz]; ring

/-- Lock-step parallel merge of two `OneRoundGadget W`s with disjoint supports. -/
@[expose] def mergeTwo {W : ℕ} (g₁ g₂ : OneRoundGadget W) (hdisj : Disjoint g₁.supp g₂.supp) :
    OneRoundGadget W where
  supp := g₁.supp ∪ g₂.supp
  pre := LineCircuit.mergeTwo g₁.pre g₂.pre (Disjoint.mono g₁.hpre g₂.hpre hdisj)
  meas := g₁.meas ∪ g₂.meas
  corr := fun m =>
    let m₁ : g₁.meas → Bool := fun q => m ⟨q.1, Finset.mem_union_left _ q.2⟩
    let m₂ : g₂.meas → Bool := fun q => m ⟨q.1, Finset.mem_union_right _ q.2⟩
    LineCircuit.mergeTwo (g₁.corr m₁) (g₂.corr m₂)
      (Disjoint.mono (g₁.hcorr m₁) (g₂.hcorr m₂) hdisj)
  hpre := by
    rw [LineCircuit.support_mergeTwo]
    exact Finset.union_subset_union g₁.hpre g₂.hpre
  hmeas := Finset.union_subset_union g₁.hmeas g₂.hmeas
  hcorr := fun m => by
    rw [LineCircuit.support_mergeTwo]
    exact Finset.union_subset_union (g₁.hcorr _) (g₂.hcorr _)

theorem depth_pre_mergeTwo {W : ℕ} (g₁ g₂ : OneRoundGadget W)
    (hdisj : Disjoint g₁.supp g₂.supp) :
    (g₁.mergeTwo g₂ hdisj).pre.depth = max g₁.pre.depth g₂.pre.depth :=
  LineCircuit.depth_mergeTwo _ _ _

theorem depth_corr_mergeTwo {W : ℕ} (g₁ g₂ : OneRoundGadget W)
    (hdisj : Disjoint g₁.supp g₂.supp) (m : ↥(g₁.meas ∪ g₂.meas) → Bool) :
    ((g₁.mergeTwo g₂ hdisj).corr m).depth =
      max (g₁.corr fun q => m ⟨q.1, Finset.mem_union_left _ q.2⟩).depth
        (g₂.corr fun q => m ⟨q.1, Finset.mem_union_right _ q.2⟩).depth :=
  LineCircuit.depth_mergeTwo _ _ _

theorem kraus_mergeTwo {W : ℕ} (g₁ g₂ : OneRoundGadget W) (hdisj : Disjoint g₁.supp g₂.supp)
    (m : ↥(g₁.meas ∪ g₂.meas) → Bool) :
    (g₁.mergeTwo g₂ hdisj).kraus m =
      g₂.kraus (fun q => m ⟨q.1, Finset.mem_union_right _ q.2⟩) *
        g₁.kraus (fun q => m ⟨q.1, Finset.mem_union_left _ q.2⟩) := by
  let m₁ : g₁.meas → Bool := fun q => m ⟨q.1, Finset.mem_union_left _ q.2⟩
  let m₂ : g₂.meas → Bool := fun q => m ⟨q.1, Finset.mem_union_right _ q.2⟩
  have hproj : projMatrix (g₁.meas ∪ g₂.meas) m =
      projMatrix g₂.meas m₂ * projMatrix g₁.meas m₁ := by
    ext y x
    rw [projMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single x]
    · rw [projMatrix_apply, projMatrix_apply]
      have hiff : (∀ q : ↥(g₁.meas ∪ g₂.meas), x q.1 = m q) ↔
          (∀ q : g₂.meas, x q.1 = m₂ q) ∧ (∀ q : g₁.meas, x q.1 = m₁ q) := by
        constructor
        · intro h
          exact ⟨fun q => h ⟨q.1, Finset.mem_union_right _ q.2⟩,
            fun q => h ⟨q.1, Finset.mem_union_left _ q.2⟩⟩
        · rintro ⟨h2, h1⟩ ⟨q, hq⟩
          rcases Finset.mem_union.mp hq with hq1 | hq2
          · exact h1 ⟨q, hq1⟩
          · exact h2 ⟨q, hq2⟩
      by_cases hyx : y = x
      · subst hyx; simp only [true_and]; rw [if_congr hiff rfl rfl]
        by_cases h2 : ∀ q : g₂.meas, y q.1 = m₂ q
        · by_cases h1 : ∀ q : g₁.meas, y q.1 = m₁ q
          · rw [ite_eq_left ⟨h2, h1⟩, ite_eq_left h2, ite_eq_left h1, mul_one]
          · rw [ite_eq_right (fun h => h1 h.2), ite_eq_left h2, ite_eq_right h1, mul_zero]
        · rw [ite_eq_right (fun h => h2 h.1), ite_eq_right h2, zero_mul]
      · simp [hyx]
    · intro z _ hz
      rw [projMatrix_apply g₁.meas m₁ z x, ite_eq_right (fun h => hz h.1), mul_zero]
    · simp
  have hcomm_c1_p2 :
      ((g₁.corr m₁).matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) * projMatrix g₂.meas m₂ =
        projMatrix g₂.meas m₂ * ((g₁.corr m₁).matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) :=
    ActsOnlyOn.comm hdisj ((actsOnlyOn_lineCircuit (g₁.corr m₁)).mono (g₁.hcorr m₁))
      ((actsOnlyOn_projMatrix g₂.meas m₂).mono g₂.hmeas)
  have hcomm_c1_pre2 :
      ((g₁.corr m₁).matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) *
          (g₂.pre.matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) =
        (g₂.pre.matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) *
          ((g₁.corr m₁).matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) :=
    ActsOnlyOn.comm hdisj ((actsOnlyOn_lineCircuit (g₁.corr m₁)).mono (g₁.hcorr m₁))
      ((actsOnlyOn_lineCircuit g₂.pre).mono g₂.hpre)
  have hcomm_p1_pre2 :
      projMatrix g₁.meas m₁ * (g₂.pre.matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) =
        (g₂.pre.matrix : Matrix (Fin W → Bool) (Fin W → Bool) ℂ) * projMatrix g₁.meas m₁ :=
    ActsOnlyOn.comm hdisj ((actsOnlyOn_projMatrix g₁.meas m₁).mono g₁.hmeas)
      ((actsOnlyOn_lineCircuit g₂.pre).mono g₂.hpre)
  simp only [kraus, mergeTwo, LineCircuit.matrix_mergeTwo, Submonoid.coe_mul, hproj]
  change ((g₂.corr m₂).matrix : Matrix _ _ ℂ) * ((g₁.corr m₁).matrix : Matrix _ _ ℂ) *
      (projMatrix g₂.meas m₂ * projMatrix g₁.meas m₁) *
      ((g₂.pre.matrix : Matrix _ _ ℂ) * (g₁.pre.matrix : Matrix _ _ ℂ)) =
    ((g₂.corr m₂).matrix : Matrix _ _ ℂ) * projMatrix g₂.meas m₂ *
      (g₂.pre.matrix : Matrix _ _ ℂ) *
      (((g₁.corr m₁).matrix : Matrix _ _ ℂ) * projMatrix g₁.meas m₁ *
        (g₁.pre.matrix : Matrix _ _ ℂ))
  calc _ = ((g₂.corr m₂).matrix : Matrix _ _ ℂ) *
            (((g₁.corr m₁).matrix : Matrix _ _ ℂ) * projMatrix g₂.meas m₂) *
            (projMatrix g₁.meas m₁ * (g₂.pre.matrix : Matrix _ _ ℂ)) *
            (g₁.pre.matrix : Matrix _ _ ℂ) := by simp only [Matrix.mul_assoc]
    _ = ((g₂.corr m₂).matrix : Matrix _ _ ℂ) *
            (projMatrix g₂.meas m₂ * ((g₁.corr m₁).matrix : Matrix _ _ ℂ)) *
            ((g₂.pre.matrix : Matrix _ _ ℂ) * projMatrix g₁.meas m₁) *
            (g₁.pre.matrix : Matrix _ _ ℂ) := by rw [hcomm_c1_p2, hcomm_p1_pre2]
    _ = ((g₂.corr m₂).matrix : Matrix _ _ ℂ) * projMatrix g₂.meas m₂ *
            (((g₁.corr m₁).matrix : Matrix _ _ ℂ) * (g₂.pre.matrix : Matrix _ _ ℂ)) *
            projMatrix g₁.meas m₁ * (g₁.pre.matrix : Matrix _ _ ℂ) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [hcomm_c1_pre2]; simp only [Matrix.mul_assoc]

theorem implementsExact_mergeTwo {W : ℕ} {g₁ g₂ : OneRoundGadget W}
    (hdisj : Disjoint g₁.supp g₂.supp) {anc₁ anc₂ : Finset (Fin W)}
    (hanc₂ : anc₂ ⊆ g₂.supp)
    {U₁ U₂ : unitaryGroup (Fin W → Bool) ℂ}
    (h₁ : g₁.ImplementsExact anc₁ U₁) (h₂ : g₂.ImplementsExact anc₂ U₂) :
    (g₁.mergeTwo g₂ hdisj).ImplementsExact (anc₁ ∪ anc₂) (U₂ * U₁) := by
  classical
  obtain ⟨c₁, hsum₁, hk₁⟩ := h₁
  obtain ⟨c₂, hsum₂, hk₂⟩ := h₂
  have hmdisj : Disjoint g₁.meas g₂.meas := Disjoint.mono g₁.hmeas g₂.hmeas hdisj
  let e : (↥(g₁.meas ∪ g₂.meas) → Bool) ≃ (g₁.meas → Bool) × (g₂.meas → Bool) :=
    { toFun := fun m =>
        (fun q => m ⟨q.1, Finset.mem_union_left _ q.2⟩,
         fun q => m ⟨q.1, Finset.mem_union_right _ q.2⟩)
      invFun := fun p q =>
        if hq1 : q.1 ∈ g₁.meas then p.1 ⟨q.1, hq1⟩
        else p.2 ⟨q.1, (Finset.mem_union.mp q.2).resolve_left hq1⟩
      left_inv := fun m => by
        funext ⟨q, hq⟩
        by_cases hq1 : q ∈ g₁.meas
        · simp [hq1]
        · simp [hq1]
      right_inv := fun ⟨m₁, m₂⟩ => by
        ext ⟨q, hq⟩
        · simp [hq]
        · have hnq1 : q ∉ g₁.meas := Finset.disjoint_right.mp hmdisj hq
          simp [hnq1] }
  refine ⟨fun m => c₂ (e m).2 * c₁ (e m).1, ?_, fun m y x hx => ?_⟩
  · change ∑ m : ↥(g₁.meas ∪ g₂.meas) → Bool, ‖c₂ (e m).2 * c₁ (e m).1‖ ^ 2 = 1
    rw [Fintype.sum_equiv e _ (fun p => ‖c₂ p.2 * c₁ p.1‖ ^ 2) (fun _ => rfl),
      Fintype.sum_prod_type]
    have hmul : ∑ p₁ : g₁.meas → Bool, ∑ p₂ : g₂.meas → Bool, ‖c₂ p₂ * c₁ p₁‖ ^ 2 =
        (∑ p₁ : g₁.meas → Bool, ‖c₁ p₁‖ ^ 2) * (∑ p₂ : g₂.meas → Bool, ‖c₂ p₂‖ ^ 2) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
      rw [norm_mul, mul_pow, mul_comm]
    rw [hmul, hsum₁, hsum₂, one_mul]
  · let m' : ↥(g₁.meas ∪ g₂.meas) → Bool := m
    change (g₁.mergeTwo g₂ hdisj).kraus m' y x = (c₂ (e m').2 * c₁ (e m').1) * _
    rw [kraus_mergeTwo g₁ g₂ hdisj m', Matrix.mul_apply, Submonoid.coe_mul, Matrix.mul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    change g₂.kraus (e m').2 y z * g₁.kraus (e m').1 z x = _
    by_cases hz2 : ∀ a ∈ anc₂, z a = false
    · have hx1 : ∀ a ∈ anc₁, x a = false := fun a ha => hx a (Finset.mem_union_left _ ha)
      rw [hk₂ (e m').2 y z hz2, hk₁ (e m').1 z x hx1]; ring
    · push Not at hz2
      obtain ⟨a, ha, hza⟩ := hz2
      have ha1 : a ∉ g₁.supp := Finset.disjoint_right.mp hdisj (hanc₂ ha)
      have hxa : x a = false := hx a (Finset.mem_union_right _ ha)
      have hne : z a ≠ x a := by rwa [hxa]
      have hk1z : g₁.kraus (e m').1 z x = 0 := (g₁.actsOnlyOn_kraus _).1 z x ⟨a, ha1, hne⟩
      have hu1z : (U₁ : Matrix _ _ ℂ) z x = 0 := by
        by_contra hne0
        have hzero : ∀ m₁ : g₁.meas → Bool, c₁ m₁ = 0 := fun m₁ => by
          have hm1 := hk₁ m₁ z x (fun b hb => hx b (Finset.mem_union_left _ hb))
          rw [(g₁.actsOnlyOn_kraus m₁).1 z x ⟨a, ha1, hne⟩] at hm1
          exact (mul_eq_zero.mp hm1.symm).resolve_right hne0
        have : ∑ m₁ : g₁.meas → Bool, ‖c₁ m₁‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun m₁ _ => by simp [hzero m₁]
        linarith
      rw [hk1z, hu1z]; ring

private def mergeListAux {W : ℕ} :
    (gs : List (OneRoundGadget W)) →
    gs.Pairwise (fun g₁ g₂ => Disjoint g₁.supp g₂.supp) →
    { M : OneRoundGadget W // M.supp = gs.foldr (fun g acc => g.supp ∪ acc) ∅ }
  | [], _ => ⟨empty W, rfl⟩
  | g :: rest, hpw =>
      let hcons := List.pairwise_cons.mp hpw
      let tail := mergeListAux rest hcons.2
      have hdisj : Disjoint g.supp tail.1.supp := by
        rw [tail.2]
        have hfold : ∀ (L : List (OneRoundGadget W)),
            (∀ X ∈ L, Disjoint g.supp X.supp) →
            Disjoint g.supp (L.foldr (fun X acc => X.supp ∪ acc) ∅) := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons X Xs ihX =>
            intro hAll
            simp only [List.foldr_cons, Finset.disjoint_union_right]
            exact ⟨hAll X List.mem_cons_self,
              ihX fun Y hY => hAll Y (List.mem_cons_of_mem _ hY)⟩
        exact hfold rest hcons.1
      ⟨g.mergeTwo tail.1 hdisj, by
        change g.supp ∪ tail.1.supp = g.supp ∪ rest.foldr (fun g acc => g.supp ∪ acc) ∅
        rw [tail.2]⟩

/-- Lock-step parallel merge of a list of pairwise-disjoint `OneRoundGadget W`s into a single
`OneRoundGadget W` with depth equal to the maximum pre-depth + 1 + maximum correction-depth. -/
def mergeList {W : ℕ} (gs : List (OneRoundGadget W))
    (hpw : gs.Pairwise fun g₁ g₂ => Disjoint g₁.supp g₂.supp) : OneRoundGadget W :=
  (mergeListAux gs hpw).1

theorem supp_mergeList {W : ℕ} (gs : List (OneRoundGadget W))
    (hpw : gs.Pairwise fun g₁ g₂ => Disjoint g₁.supp g₂.supp) :
    (mergeList gs hpw).supp = gs.foldr (fun g acc => g.supp ∪ acc) ∅ :=
  (mergeListAux gs hpw).2

theorem depth_toDynamic_mergeList_le {W : ℕ} (gs : List (OneRoundGadget W))
    (hpw : gs.Pairwise fun g₁ g₂ => Disjoint g₁.supp g₂.supp) {d₁ d₂ : ℕ}
    (h1 : ∀ g ∈ gs, g.pre.depth ≤ d₁)
    (h2 : ∀ g ∈ gs, ∀ m, (g.corr m).depth ≤ d₂) :
    (mergeList gs hpw).toDynamic.depth ≤ d₁ + 1 + d₂ := by
  have hpre : (mergeList gs hpw).pre.depth ≤ d₁ := by
    induction gs with
    | nil => simp [mergeList, mergeListAux, empty, LineCircuit.depth_nil]
    | cons g rest ih =>
      simp only [mergeList, mergeListAux, depth_pre_mergeTwo]
      exact max_le (h1 g List.mem_cons_self)
        (ih (List.pairwise_cons.mp hpw).2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => h2 x (List.mem_cons_of_mem _ hx)))
  have hcorr : ∀ m, ((mergeList gs hpw).corr m).depth ≤ d₂ := by
    clear hpre
    induction gs with
    | nil => intro _; simp [mergeList, mergeListAux, empty, LineCircuit.depth_nil]
    | cons g rest ih =>
      intro m
      let tail := mergeListAux rest (List.pairwise_cons.mp hpw).2
      have htail := ih (List.pairwise_cons.mp hpw).2
        (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
      have hd : Disjoint g.supp tail.1.supp := by
        rw [tail.2]
        have hfold : ∀ (L : List (OneRoundGadget W)),
            (∀ X ∈ L, Disjoint g.supp X.supp) →
            Disjoint g.supp (L.foldr (fun X acc => X.supp ∪ acc) ∅) := by
          intro L; induction L with
          | nil => intro _; simp
          | cons X Xs ihX =>
            intro hAll; simp only [List.foldr_cons, Finset.disjoint_union_right]
            exact ⟨hAll X List.mem_cons_self, ihX fun Y hY => hAll Y (List.mem_cons_of_mem _ hY)⟩
        exact hfold rest (List.pairwise_cons.mp hpw).1
      let m' : ↥(g.meas ∪ tail.1.meas) → Bool := m
      change ((g.mergeTwo tail.1 hd).corr m').depth ≤ d₂
      rw [depth_corr_mergeTwo g tail.1 hd m']
      exact max_le (h2 g List.mem_cons_self _)
        (htail fun q => m' ⟨q.1, Finset.mem_union_right _ q.2⟩)
  exact depth_toDynamic_le _ hpre hcorr

theorem implementsExact_mergeList {W : ℕ} (anc : Finset (Fin W))
    (specs : List (OneRoundGadget W × unitaryGroup (Fin W → Bool) ℂ))
    (hpw : (specs.map Prod.fst).Pairwise fun g₁ g₂ => Disjoint g₁.supp g₂.supp)
    (hspec : ∀ p ∈ specs, p.1.ImplementsExact (anc ∩ p.1.supp) p.2) :
    (mergeList (specs.map Prod.fst) hpw).ImplementsExact
      (anc ∩ (mergeList (specs.map Prod.fst) hpw).supp)
      (specs.foldr (fun p acc => acc * p.2) 1) := by
  induction specs with
  | nil =>
    simp only [List.foldr_nil, mergeList]
    exact implementsExact_empty W _
  | cons p rest ih =>
    have hcons := List.pairwise_cons.mp hpw
    have htail := ih hcons.2 fun q hq => hspec q (List.mem_cons_of_mem _ hq)
    have hp := hspec p List.mem_cons_self
    let tail := mergeListAux (rest.map Prod.fst) hcons.2
    have hdisj : Disjoint p.1.supp tail.1.supp := by
      rw [tail.2]
      have hfold : ∀ (L : List (OneRoundGadget W)),
          (∀ X ∈ L, Disjoint p.1.supp X.supp) →
          Disjoint p.1.supp (L.foldr (fun X acc => X.supp ∪ acc) ∅) := by
        intro L; induction L with
        | nil => intro _; simp
        | cons X Xs ihX =>
          intro hAll; simp only [List.foldr_cons, Finset.disjoint_union_right]
          exact ⟨hAll X List.mem_cons_self, ihX fun Y hY => hAll Y (List.mem_cons_of_mem _ hY)⟩
      exact hfold (rest.map Prod.fst) hcons.1
    simp only [List.foldr_cons, mergeList]
    have hunion : anc ∩ (p.1.supp ∪ tail.1.supp) =
        (anc ∩ p.1.supp) ∪ (anc ∩ tail.1.supp) :=
      Finset.inter_union_distrib_left _ _ _
    change (p.1.mergeTwo tail.1 hdisj).ImplementsExact (anc ∩ (p.1.supp ∪ tail.1.supp)) _
    rw [hunion]
    exact implementsExact_mergeTwo hdisj Finset.inter_subset_right hp htail

theorem implementsUnitary_mergeList {W : ℕ} (anc : Finset (Fin W))
    (specs : List (OneRoundGadget W × unitaryGroup (Fin W → Bool) ℂ))
    (hpw : (specs.map Prod.fst).Pairwise fun g₁ g₂ => Disjoint g₁.supp g₂.supp)
    (hspec : ∀ p ∈ specs, p.1.ImplementsExact (anc ∩ p.1.supp) p.2) :
    (mergeList (specs.map Prod.fst) hpw).toDynamic.ImplementsUnitary anc
      (specs.foldr (fun p acc => acc * p.2) 1) :=
  implementsUnitary_of_implementsExact
    ((implementsExact_mergeList anc specs hpw hspec).mono Finset.inter_subset_left)

end OneRoundGadget

end Papers.arxiv_2504_20832
