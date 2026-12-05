module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jia, Yury Polyanskiy, Alexander
   Rakhlin, "A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher
   Complexity", arXiv:2509.20618 (v1), https://arxiv.org/abs/2509.20618. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2509_20618.Defs

import PaperLib.Probability.EmpiricalProcess.Shattering
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Non-Sequential Gapped Covering Bounds

Finite-alphabet and real-valued non-sequential $\ell_\infty$ covering number bounds in terms of the
non-sequential gapped scale-sensitive dimensions for `arXiv:2509.20618v1`.

## Main declarations
- `Papers.arxiv_2509_20618.two_pow_le_card_of_nonseqGappedShatters`,
  `Papers.arxiv_2509_20618.two_pow_le_ncard_of_nonseqGappedShatters`,
  `Papers.arxiv_2509_20618.nonseqGappedDim_lt_top_of_finite`: finite-alphabet and finite-class
  cardinality bounds under positive-scale gapped shattering.
- `Papers.arxiv_2509_20618.nonseqCoveringNumber_ne_top`,
  `Papers.arxiv_2509_20618.log_nonseqCoveringNumber_le`: finite-alphabet covering finiteness and
  logarithmic upper bound $16 d \log^2(e n |Y|)$ for $\alpha \ge 0$.
- `Papers.arxiv_2509_20618.log_nonseqRealCoveringNumber_le_of_net`,
  `Papers.arxiv_2509_20618.log_nonseqRealCoveringNumber_le`: real-valued gapped covering bounds
  via finite $\beta$-nets on $[-1, 1]$ and under $|a - b|$.

## Source correspondence
Section 2.1–2.2 and Appendix A.1–A.2 of `arXiv:2509.20618v1`: `\label{def: non-sequential-finite}`
(`natarajan.tex:114-121`), `\label{lem: non-sequential-integer}` (`natarajan.tex:132-135`, proof
`L408-482`), and `\label{prop: non-covering-fat}` (`natarajan.tex:170-175`, proof `L484-506`).

## Formalization Notes
Corrects Appendix A.1–A.2 typographical glitches (`natarajan.tex:426, 428, 474, 492, 497`) listed
in `README.md#formalization-notes` item 6, and handles `β > 2` directly in
`log_nonseqRealCoveringNumber_le` where the
Euclidean net size `⌊2 / β⌋` in `natarajan.tex:173` vanishes.
-/

public section
noncomputable section

namespace Papers.arxiv_2509_20618

open Finset Filter ProbabilityTheory Real Set

/-! ### 1. Finite Gapped Shattering Bounds -/

section ShatteringBounds

private lemma log_toNat_le_of_le_nat {x : ℕ∞} {k : ℕ} (hk : 1 ≤ k) (hx : x ≤ k) :
    x ≠ ⊤ ∧ Real.log (x.toNat : ℝ) ≤ Real.log (k : ℝ) := by
  have hne : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hx
  have hle : x.toNat ≤ k := by rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne]; exact hx
  refine ⟨hne, ?_⟩; rcases Nat.eq_zero_or_pos x.toNat with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg (by exact_mod_cast hk)
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- Finite-alphabet exponential cardinality bound: if $F \subseteq (X \to Y)$ shatters a $d$-tuple
at scale $\alpha > 0$, then $2^d \le |Y|^d$. -/
theorem two_pow_le_card_of_nonseqGappedShatters [Fintype Y] {F : Set (X → Y)} {α : ℝ} (hα : 0 < α)
    {d : ℕ} {x : Fin d → X} (h : NonseqGappedShatters F α d x) : 2 ^ d ≤ (Fintype.card Y) ^ d := by
  obtain ⟨_, s, hs, _⟩ := nonseqGappedShatters_iff.mp h
  let φ : (Fin d → Bool) → (Fin d → Y) := fun ε t ↦ if ε t then (s t).2 else (s t).1
  have hinj : Function.Injective φ := fun ε₁ ε₂ hEq ↦ funext fun t ↦ by
    by_contra hne; have hval := congrFun hEq t
    have hsame : (s t).2 = (s t).1 := by cases h1 : ε₁ t <;> cases h2 : ε₂ t <;> simp_all [φ]
    linarith [hs t, show dist (s t).2 (s t).1 = 0 by rw [hsame, dist_self]]
  simpa using Fintype.card_le_of_injective φ hinj

/-- Finite-class exponential cardinality bound: if a finite class $F \subseteq (X \to Y)$ shatters
a $d$-tuple at scale $\alpha > 0$, then $2^d \le |F|$. -/
theorem two_pow_le_ncard_of_nonseqGappedShatters {F : Set (X → Y)} (hF : F.Finite) {α : ℝ}
    (hα : 0 < α) {d : ℕ} {x : Fin d → X} (h : NonseqGappedShatters F α d x) : 2 ^ d ≤ F.ncard := by
  classical
  obtain ⟨_, s, hs, hreal⟩ := nonseqGappedShatters_iff.mp h; let _ : Fintype F := hF.fintype
  let φ : (Fin d → Bool) → F := fun ε ↦ ⟨(hreal ε).choose, (hreal ε).choose_spec.1⟩
  have hinj : Function.Injective φ := fun ε₁ ε₂ hEq ↦ funext fun t ↦ by
    by_contra hne
    have hf := congrFun (Subtype.ext_iff.mp hEq) (x t); dsimp [φ] at hf
    have h1 := (hreal ε₁).choose_spec.2 t; have h2 := (hreal ε₂).choose_spec.2 t
    have hsame : (s t).2 = (s t).1 := by cases b1 : ε₁ t <;> cases b2 : ε₂ t <;> simp_all
    linarith [hs t, show dist (s t).2 (s t).1 = 0 by rw [hsame, dist_self]]
  have hcard := Fintype.card_le_of_injective φ hinj
  rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, (Set.Finite.card_toFinset hF).symm,
    ← Set.ncard_eq_toFinset_card F hF] at hcard

/-- Every finite function class has finite non-sequential gapped dimension at scales
$\alpha > 0$. -/
theorem nonseqGappedDim_lt_top_of_finite {F : Set (X → Y)} (hF : F.Finite) {α : ℝ} (hα : 0 < α) :
    nonseqGappedDim F α < ⊤ := by
  rw [nonseqGappedDim_def]
  refine lt_of_le_of_lt (sSup_le fun _ ⟨d, hEq, hx⟩ ↦ ?_) (ENat.natCast_lt_top F.ncard)
  obtain ⟨_, hx'⟩ := hasNonseqGappedDimGe_iff.mp hx
  exact hEq ▸ Nat.cast_le.mpr ((Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans
    (two_pow_le_ncard_of_nonseqGappedShatters hF hα hx'))

end ShatteringBounds

/-! ### 2. Finite-Alphabet Covering Bound -/

section FiniteAlphabetCovering

private lemma nonseqCoveringNumber_zero_le_one {X Y : Type*} [PseudoMetricSpace Y]
    (F : Set (X → Y)) (x : Fin 0 → X) (α : ℝ) : nonseqCoveringNumber F x α ≤ 1 := by
  have hcov : IsNonseqCover F x α {Fin.elim0} :=
    isNonseqCover_iff.mpr fun _ _ ↦ ⟨Fin.elim0, Finset.mem_singleton_self _, fun t ↦ Fin.elim0 t⟩
  simpa using nonseqCoveringNumber_le_card hcov

private lemma nonseqCoveringNumber_le_card_pow {X Y : Type*} [PseudoMetricSpace Y] [Fintype Y]
    (F : Set (X → Y)) {n : ℕ} (x : Fin n → X) {α : ℝ} (hα : 0 ≤ α) :
    nonseqCoveringNumber F x α ≤ ((Fintype.card Y) ^ n : ℕ∞) := by
  have hcov : IsNonseqCover F x α Finset.univ :=
    isNonseqCover_iff.mpr fun f _ ↦ ⟨fun t ↦ f (x t), Finset.mem_univ _, fun _ ↦ by simpa using hα⟩
  exact (nonseqCoveringNumber_le_card hcov).trans_eq (by simp)

/-- Over a finite codomain $Y$, the non-sequential covering number is finite whenever
$\alpha \ge 0$. -/
theorem nonseqCoveringNumber_ne_top {X Y : Type*} [PseudoMetricSpace Y] [Finite Y]
    (F : Set (X → Y)) {n : ℕ} (x : Fin n → X) {α : ℝ} (hα : 0 ≤ α) :
    nonseqCoveringNumber F x α ≠ ⊤ := by
  let _ := Fintype.ofFinite Y
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (nonseqCoveringNumber_le_card_pow F x hα)

private abbrev Pair (n : ℕ) (Y : Type*) : Type _ := Σ X' : Finset (Fin n), X' → Y × Y
private def IsSepOn {Y : Type*} [PseudoMetricSpace Y] (α : ℝ) {n : ℕ}
    (Xtilde : Finset (Fin n)) (G : Finset (Fin n → Y)) : Prop :=
  ∀ u ∈ G, ∀ v ∈ G, u ≠ v → ∃ t ∈ Xtilde, α ≤ dist (u t) (v t)
private def ShattersOn {Y : Type*} [PseudoMetricSpace Y] (α : ℝ) {n : ℕ}
    (Xtilde : Finset (Fin n)) (G : Finset (Fin n → Y)) (p : Pair n Y) : Prop :=
  p.1 ⊆ Xtilde ∧ (∀ t : p.1, α ≤ dist (p.2 t).2 (p.2 t).1) ∧
  (∀ ε : p.1 → Bool, ∃ u ∈ G, ∀ t : p.1, u t.1 = if ε t then (p.2 t).2 else (p.2 t).1)
private def shatteredFinset {Y : Type*} [Fintype Y] [PseudoMetricSpace Y] (α : ℝ) {n : ℕ}
    (Xtilde : Finset (Fin n)) (G : Finset (Fin n → Y)) : Finset (Pair n Y) :=
  let _ := Classical.propDecidable; Finset.univ.filter (ShattersOn α Xtilde G)
private lemma mem_shatteredFinset {Y : Type*} [Fintype Y] [PseudoMetricSpace Y] (α : ℝ) {n : ℕ}
    {Xtilde : Finset (Fin n)} {G : Finset (Fin n → Y)} {p : Pair n Y} :
    p ∈ shatteredFinset α Xtilde G ↔ ShattersOn α Xtilde G p := by
  let _ := Classical.propDecidable; simp [shatteredFinset]
private lemma shatteredFinset_mono {Y : Type*} [Fintype Y] [PseudoMetricSpace Y] (α : ℝ) {n : ℕ}
    {X₁ X₂ : Finset (Fin n)} (hX : X₁ ⊆ X₂) {G₁ G₂ : Finset (Fin n → Y)} (hG : G₁ ⊆ G₂) :
    shatteredFinset α X₁ G₁ ⊆ shatteredFinset α X₂ G₂ := fun p hp ↦ by
  rw [mem_shatteredFinset] at hp ⊢
  exact ⟨hp.1.trans hX, hp.2.1, fun ε ↦ let ⟨u, hu, hEq⟩ := hp.2.2 ε; ⟨u, hG hu, hEq⟩⟩
private lemma exists_sep_cover {X Y : Type*} [PseudoMetricSpace Y] {F : Set (X → Y)} {α : ℝ}
    (hα : 0 < α) {n : ℕ} (x : Fin n → X) {F_restr : Finset (Fin n → Y)}
    (hrestr : ∀ f ∈ F, (fun t ↦ f (x t)) ∈ F_restr) :
    ∃ U ⊆ F_restr, IsSepOn α Finset.univ U ∧ IsNonseqCover F x α U := by
  classical
  let C := F_restr.powerset.filter (IsSepOn α Finset.univ)
  have h0 : (∅ : Finset (Fin n → Y)) ∈ C := Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset _, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  obtain ⟨U, hUC, hmax⟩ := Finset.exists_max_image C Finset.card ⟨∅, h0⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hUC
  refine ⟨U, hUC.1, hUC.2, isNonseqCover_iff.mpr fun f hf ↦ ?_⟩
  let w : Fin n → Y := fun t ↦ f (x t)
  by_cases hwU : w ∈ U
  · exact ⟨w, hwU, fun _ ↦ by simpa [w] using hα.le⟩
  · have hnot : ¬ IsSepOn α Finset.univ (insert w U) := fun hsep ↦ by
      have hcard := hmax (insert w U) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset (hrestr f hf) hUC.1), hsep⟩)
      rw [Finset.card_insert_of_notMem hwU] at hcard; omega
    simp only [IsSepOn, not_forall, not_exists, not_and] at hnot
    obtain ⟨u, hu, v, hv, huv, hlt⟩ := hnot
    rcases Finset.mem_insert.mp hu with rfl | huU <;> rcases Finset.mem_insert.mp hv with rfl | hvU
    · exact False.elim (huv rfl)
    · exact ⟨v, hvU, fun t ↦ le_of_not_ge (hlt t (Finset.mem_univ t))⟩
    · exact ⟨u, huU, fun t ↦ by rw [dist_comm]; exact le_of_not_ge (hlt t (Finset.mem_univ t))⟩
    · exact False.elim (let ⟨t, _, ht⟩ := hUC.2 u huU v hvU huv; hlt t (Finset.mem_univ t) ht)

private lemma card_shatteredFinset_le {X Y : Type*} [Fintype Y] [PseudoMetricSpace Y]
    {F : Set (X → Y)} {α : ℝ} (hα : 0 < α) {d : ℕ} (hd : nonseqGappedDim F α ≤ d)
    {n : ℕ} (x : Fin n → X) {F_restr U : Finset (Fin n → Y)}
    (hUF : U ⊆ F_restr) (hrestr_mem : ∀ u ∈ F_restr, ∃ f ∈ F, (fun t ↦ f (x t)) = u) :
    (shatteredFinset α Finset.univ U).card ≤
      ∑ i ∈ Finset.range (d + 1), n.choose i * (Fintype.card Y) ^ (2 * i) := by
  classical
  let _ : DecidableEq Y := Classical.decEq Y
  have hcard_le : ∀ p ∈ shatteredFinset α Finset.univ U, p.1.card ≤ d := fun p hp ↦ by
    obtain ⟨_, hs, hreal⟩ := (mem_shatteredFinset α).mp hp
    let k := p.1.card; let e : Fin k ≃ p.1 := (Fintype.equivFinOfCardEq (Fintype.card_coe p.1)).symm
    let x' : Fin k → X := fun j ↦ x (e j).1
    have hinj : Function.Injective x' := fun j₁ j₂ hEq ↦ e.injective <| by
      by_contra hne
      obtain ⟨u₁, hu₁, h1⟩ := hreal (fun _ ↦ true)
      obtain ⟨u₂, hu₂, h2⟩ := hreal (fun t ↦ decide (t = e j₁))
      obtain ⟨f₁, _, hf₁⟩ := hrestr_mem u₁ (hUF hu₁); obtain ⟨f₂, _, hf₂⟩ := hrestr_mem u₂ (hUF hu₂)
      have ha : (p.2 (e j₁)).2 = (p.2 (e j₂)).2 := by
        have h1a := h1 (e j₁); have h1b := h1 (e j₂); simp only [↓reduceIte] at h1a h1b
        rw [← h1a, ← h1b, ← hf₁]; exact congrArg f₁ hEq
      have hb : (p.2 (e j₁)).2 = (p.2 (e j₂)).1 := by
        have h2a := h2 (e j₁); have h2b := h2 (e j₂)
        simp only [decide_true, ↓reduceIte, decide_eq_false_iff_not.mpr (Ne.symm hne),
          Bool.false_eq_true] at h2a h2b
        rw [← h2a, ← h2b, ← hf₂]; exact congrArg f₂ hEq
      linarith [hs (e j₂), show dist (p.2 (e j₂)).2 (p.2 (e j₂)).1 = 0 by rw [← ha, hb, dist_self]]
    have hshat : NonseqGappedShatters F α k x' := nonseqGappedShatters_iff.mpr
      ⟨hinj, fun j ↦ p.2 (e j), fun j ↦ hs (e j), fun ε ↦
        let ⟨u, hu, hEq⟩ := hreal (fun t ↦ ε (e.symm t))
        let ⟨f, hf, hfu⟩ := hrestr_mem u (hUF hu)
        ⟨f, hf, fun j ↦ by simpa [x', ← hfu] using hEq (e j)⟩⟩
    by_contra! hgt
    exact (nonseqGappedDim_le_nat_iff.mp hd)
      (HasNonseqGappedDimGe.anti_dim hgt (hasNonseqGappedDimGe_iff.mpr ⟨x', hshat⟩))
  let T : Finset (Pair n Y) := (Finset.range (d + 1)).biUnion fun i ↦
    ((Finset.univ : Finset (Fin n)).powersetCard i).sigma fun X' ↦
      (Finset.univ : Finset (X' → Y × Y))
  have hsub : shatteredFinset α Finset.univ U ⊆ T := fun p hp ↦
    Finset.mem_biUnion.mpr ⟨p.1.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (hcard_le p hp)),
      Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_univ _⟩⟩
  refine (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_))
  rw [Finset.card_sigma, Finset.sum_congr rfl (g := fun _ ↦ (Fintype.card Y) ^ (2 * i)) fun X' hX' ↦
    by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe,
      (Finset.mem_powersetCard.mp hX').2, ← sq, ← pow_mul, mul_comm 2 i]]
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
private def ShattersAtLeast {Y : Type*} [Fintype Y] [PseudoMetricSpace Y]
    (α : ℝ) {n : ℕ} (F_restr : Finset (Fin n → Y)) (h l k : ℕ) : Prop :=
  ∀ Xtilde : Finset (Fin n), Xtilde.card = l →
    ∀ G : Finset (Fin n → Y), G ⊆ F_restr → G.card = h → IsSepOn α Xtilde G →
      k ≤ (shatteredFinset α Xtilde G).card
private lemma shattersAtLeast_mono_h {Y : Type*} [Fintype Y] [PseudoMetricSpace Y] {α : ℝ} {n : ℕ}
    {F_restr : Finset (Fin n → Y)} {h₁ h₂ l k : ℕ} (hh : h₁ ≤ h₂)
    (H : ShattersAtLeast α F_restr h₁ l k) : ShattersAtLeast α F_restr h₂ l k :=
  fun Xtilde hX _ hGF hG hsep ↦
    let ⟨G', hG'G, hG'card⟩ := Finset.exists_subset_card_eq (hG ▸ hh)
    (H Xtilde hX G' (hG'G.trans hGF) hG'card
      fun u hu v hv huv ↦ hsep u (hG'G hu) v (hG'G hv) huv).trans
      (Finset.card_le_card (shatteredFinset_mono α Finset.Subset.rfl hG'G))
private lemma shattersAtLeast_two {Y : Type*} [Fintype Y] [PseudoMetricSpace Y]
    (α : ℝ) {n : ℕ} (F_restr : Finset (Fin n → Y)) (l : ℕ) : ShattersAtLeast α F_restr 2 l 1 := by
  classical
  let _ : DecidableEq (Fin n → Y) := Classical.decEq _; intro Xtilde _ G _ hG hsep
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hG
  obtain ⟨t₀, ht₀, hdist⟩ := hsep u (Finset.mem_insert_self _ _)
    v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) huv
  refine Finset.card_pos.mpr ⟨⟨{t₀}, fun _ ↦ (v t₀, u t₀)⟩, (mem_shatteredFinset α).mpr
    ⟨Finset.singleton_subset_iff.mpr ht₀, fun _ ↦ hdist, fun ε ↦ ?_⟩⟩
  cases hb : ε ⟨t₀, Finset.mem_singleton_self _⟩
  · refine ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun t ↦ ?_⟩
    obtain rfl : t = ⟨t₀, Finset.mem_singleton_self _⟩ := Subsingleton.elim _ _; simp [hb]
  · refine ⟨u, Finset.mem_insert_self _ _, fun t ↦ ?_⟩
    obtain rfl : t = ⟨t₀, Finset.mem_singleton_self _⟩ := Subsingleton.elim _ _; simp [hb]
private def extPair {n : ℕ} {Y : Type*} (xStar : Fin n) (jStar iStar : Y) (p : Pair n Y) :
    Pair n Y :=
  ⟨insert xStar p.1, fun t ↦ if h : t.1 = xStar then (jStar, iStar)
    else p.2 ⟨t.1, (Finset.mem_insert.mp t.2).resolve_left h⟩⟩
private lemma exists_fiber_ge_of_mul_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (ψ : A → B) {q : ℕ} (hq : 1 ≤ q) (hA : 0 < Fintype.card A)
    (hcard : Fintype.card B * q ≤ Fintype.card A) :
    ∃ b : B, q ≤ (Finset.univ.filter fun a ↦ ψ a = b).card := by
  by_contra! hlt
  have hsum : Fintype.card A ≤ Fintype.card B * (q - 1) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := ψ)
      (t := (Finset.univ : Finset B)) (fun a _ ↦ Finset.mem_univ (ψ a))]
    exact (Finset.sum_le_sum fun b _ ↦ Nat.le_pred_of_lt (hlt b)).trans
      (by simp [Finset.sum_const, smul_eq_mul])
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hA
  have := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hq zero_lt_one) (Fintype.card_pos_iff.mpr ⟨ψ a⟩)
  omega
private lemma exists_pigeonhole_triple {Y : Type*} [Fintype Y] [Nonempty Y] [PseudoMetricSpace Y]
    {α : ℝ} (hα : 0 < α) {n l m : ℕ} (hm : 1 ≤ m) {Xtilde : Finset (Fin n)}
    (hX : Xtilde.card = l + 1) {G : Finset (Fin n → Y)}
    (hG : G.card = 4 * (l + 1) * (Fintype.card Y) ^ 2 * m) (hsep : IsSepOn α Xtilde G) :
    ∃ (xStar : Fin n) (_ : xStar ∈ Xtilde) (iStar jStar : Y) (F₁ F₂ : Finset (Fin n → Y)),
      F₁ ⊆ G ∧ F₂ ⊆ G ∧ 2 * m ≤ F₁.card ∧ 2 * m ≤ F₂.card ∧ α ≤ dist iStar jStar ∧
      (∀ u ∈ F₁, u xStar = iStar) ∧ (∀ v ∈ F₂, v xStar = jStar) ∧
      IsSepOn α (Xtilde.erase xStar) F₁ ∧ IsSepOn α (Xtilde.erase xStar) F₂ := by
  classical
  let _ : DecidableEq Y := Classical.decEq Y; let M := Fintype.card Y
  let K := 2 * (l + 1) * M ^ 2 * m
  have hKpos : 0 < K := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos l))
    (sq_pos_of_pos Fintype.card_pos)) hm
  let e : Fin (2 * K) ≃ G := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hG]; ring)).symm
  let f : Fin K → (Fin n → Y) := fun r ↦ (e ⟨2 * r.val, by have := r.isLt; omega⟩).1
  let g : Fin K → (Fin n → Y) := fun r ↦ (e ⟨2 * r.val + 1, by have := r.isLt; omega⟩).1
  have hfG : ∀ r, f r ∈ G := fun r ↦ (e ⟨2 * r.val, by have := r.isLt; omega⟩).2
  have hgG : ∀ r, g r ∈ G := fun r ↦ (e ⟨2 * r.val + 1, by have := r.isLt; omega⟩).2
  have hchoice : ∀ r : Fin K, ∃ t ∈ Xtilde, α ≤ dist (f r t) (g r t) := fun r ↦
    hsep (f r) (hfG r) (g r) (hgG r) fun hEq ↦ by
      have := congrArg Fin.val (e.injective (Subtype.ext hEq)); dsimp at this; omega
  let ψ : Fin K → Xtilde × Y × Y := fun r ↦
    let t := (hchoice r).choose; (⟨t, (hchoice r).choose_spec.1⟩, f r t, g r t)
  have hψ_spec : ∀ r, f r (ψ r).1.1 = (ψ r).2.1 ∧ g r (ψ r).1.1 = (ψ r).2.2 ∧
      α ≤ dist (ψ r).2.1 (ψ r).2.2 := fun r ↦ ⟨rfl, rfl, (hchoice r).choose_spec.2⟩
  have hmul : Fintype.card (Xtilde × Y × Y) * (2 * m) ≤ Fintype.card (Fin K) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, hX, Fintype.card_fin]
    change (l + 1) * (M * M) * (2 * m) ≤ K; dsimp [K]; ring_nf; rfl
  obtain ⟨⟨⟨xStar, hxStar⟩, iStar, jStar⟩, h2mR⟩ :=
    exists_fiber_ge_of_mul_le ψ (by omega : 1 ≤ 2 * m) (by simpa using hKpos) hmul
  let R : Finset (Fin K) := Finset.univ.filter fun r ↦ ψ r = (⟨xStar, hxStar⟩, iStar, jStar)
  obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2 * m) h2mR)
  have hinjf : Function.Injective f := fun _ _ hEq ↦ Fin.ext <| by
    have := congrArg Fin.val (e.injective (Subtype.ext hEq)); dsimp at this; omega
  have hinjg : Function.Injective g := fun _ _ hEq ↦ Fin.ext <| by
    have := congrArg Fin.val (e.injective (Subtype.ext hEq)); dsimp at this; omega
  let F₁ := R.image f; let F₂ := R.image g
  have hF₁G : F₁ ⊆ G := Finset.image_subset_iff.mpr fun r _ ↦ hfG r
  have hF₂G : F₂ ⊆ G := Finset.image_subset_iff.mpr fun r _ ↦ hgG r
  have hF₁const : ∀ u ∈ F₁, u xStar = iStar := fun u hu ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    have h1 := (hψ_spec r).1; rw [(Finset.mem_filter.mp hr).2] at h1; exact h1
  have hF₂const : ∀ v ∈ F₂, v xStar = jStar := fun v hv ↦ by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    have h2 := (hψ_spec r).2.1; rw [(Finset.mem_filter.mp hr).2] at h2; exact h2
  have hdist0 : α ≤ dist iStar jStar := by
    have h3 := (hψ_spec r₀).2.2; rwa [(Finset.mem_filter.mp hr₀).2] at h3
  have hsep_sub : ∀ (H : Finset (Fin n → Y)) (c : Y), H ⊆ G → (∀ u ∈ H, u xStar = c) →
      IsSepOn α (Xtilde.erase xStar) H := fun H c hHG hc u hu v hv huv ↦ by
    obtain ⟨t, ht, hdt⟩ := hsep u (hHG hu) v (hHG hv) huv
    refine ⟨t, Finset.mem_erase.mpr ⟨?_, ht⟩, hdt⟩
    rintro rfl; rw [hc u hu, hc v hv, dist_self] at hdt; linarith
  exact ⟨xStar, hxStar, iStar, jStar, F₁, F₂, hF₁G, hF₂G,
    (Finset.card_image_of_injective R hinjf).symm ▸ h2mR,
    (Finset.card_image_of_injective R hinjg).symm ▸ h2mR, hdist0, hF₁const, hF₂const,
    hsep_sub F₁ iStar hF₁G hF₁const, hsep_sub F₂ jStar hF₂G hF₂const⟩

private lemma extPair_realize {n : ℕ} {Y : Type*} {xStar : Fin n} {jStar iStar : Y} {p : Pair n Y}
    {w : Fin n → Y} {b : Bool} {ε : (extPair xStar jStar iStar p).1 → Bool}
    (hb : ε ⟨xStar, Finset.mem_insert_self _ _⟩ = b) (hwx : w xStar = if b then iStar else jStar)
    (hwp : ∀ t : p.1, w t.1 =
      if ε ⟨t.1, Finset.mem_insert_of_mem t.2⟩ then (p.2 t).2 else (p.2 t).1)
    (t : (extPair xStar jStar iStar p).1) :
    w t.1 = if ε t then ((extPair xStar jStar iStar p).2 t).2
      else ((extPair xStar jStar iStar p).2 t).1 := by
  by_cases htx : t.1 = xStar
  · let t₀ : ↥(extPair xStar jStar iStar p).1 := ⟨xStar, Finset.mem_insert_self _ _⟩
    rw [show t = t₀ from Subtype.ext htx, hb]; cases b <;> simpa [extPair, t₀] using hwx
  · have ht_mem : t.1 ∈ p.1 := (Finset.mem_insert.mp t.2).resolve_left htx
    let t₁ : ↥(extPair xStar jStar iStar p).1 := ⟨t.1, Finset.mem_insert_of_mem ht_mem⟩
    have hite : (extPair xStar jStar iStar p).2 t₁ = p.2 ⟨t.1, ht_mem⟩ := by simp [extPair, t₁, htx]
    rw [show t = t₁ from Subtype.ext rfl, hite]; exact hwp ⟨t.1, ht_mem⟩

private lemma shattersAtLeast_step {Y : Type*} [Fintype Y] [Nonempty Y] [PseudoMetricSpace Y]
    {α : ℝ} (hα : 0 < α) {n : ℕ} (F_restr : Finset (Fin n → Y)) {l m k : ℕ} (hm : 1 ≤ m)
    (H : ShattersAtLeast α F_restr (2 * m) l k) :
    ShattersAtLeast α F_restr (4 * (l + 1) * (Fintype.card Y) ^ 2 * m) (l + 1) (2 * k) := by
  classical
  let _ : DecidableEq Y := Classical.decEq Y; intro Xtilde hX G hGF hG hsep
  obtain ⟨xStar, hxStar, iStar, jStar, F₁, F₂, hF₁G, hF₂G, hF₁card, hF₂card, hdistStar,
    hF₁const, hF₂const, hsep₁, hsep₂⟩ := exists_pigeonhole_triple hα hm hX hG hsep
  have hXerase : (Xtilde.erase xStar).card = l := by
    rw [Finset.card_erase_of_mem hxStar, hX, Nat.add_sub_cancel]
  let U := shatteredFinset α (Xtilde.erase xStar) F₁
  let V := shatteredFinset α (Xtilde.erase xStar) F₂
  have hkU : k ≤ U.card :=
    shattersAtLeast_mono_h hF₁card H (Xtilde.erase xStar) hXerase F₁ (hF₁G.trans hGF) rfl hsep₁
  have hkV : k ≤ V.card :=
    shattersAtLeast_mono_h hF₂card H (Xtilde.erase xStar) hXerase F₂ (hF₂G.trans hGF) rfl hsep₂
  have hUVsub : U ∪ V ⊆ shatteredFinset α Xtilde G := Finset.union_subset
    (shatteredFinset_mono α (Finset.erase_subset _ _) hF₁G)
    (shatteredFinset_mono α (Finset.erase_subset _ _) hF₂G)
  let φ := extPair xStar jStar iStar
  have hnotMem : ∀ q ∈ U ∪ V, xStar ∉ q.1 := fun q hq hx ↦ by
    rcases Finset.mem_union.mp hq with hqU | hqV <;>
      exact (Finset.mem_erase.mp (((mem_shatteredFinset α).mp ‹_›).1 hx)).1 rfl
  have himg_sub : (U ∩ V).image φ ⊆ shatteredFinset α Xtilde G := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hpU := (mem_shatteredFinset α).mp (Finset.mem_inter.mp hp).1
    have hpV := (mem_shatteredFinset α).mp (Finset.mem_inter.mp hp).2
    refine (mem_shatteredFinset α).mpr
      ⟨Finset.insert_subset hxStar (hpU.1.trans (Finset.erase_subset _ _)), fun t ↦ ?_, fun ε ↦ ?_⟩
    · dsimp [φ, extPair]; split_ifs with htx
      · exact hdistStar
      · exact hpU.2.1 ⟨t.1, (Finset.mem_insert.mp t.2).resolve_left htx⟩
    · let ε' : p.1 → Bool := fun t ↦ ε ⟨t.1, Finset.mem_insert_of_mem t.2⟩
      cases hεx : ε ⟨xStar, Finset.mem_insert_self _ _⟩
      · obtain ⟨v, hvF₂, hvEq⟩ := hpV.2.2 ε'
        exact ⟨v, hF₂G hvF₂, extPair_realize hεx (hF₂const v hvF₂) hvEq⟩
      · obtain ⟨u, huF₁, huEq⟩ := hpU.2.2 ε'
        exact ⟨u, hF₁G huF₁, extPair_realize hεx (hF₁const u huF₁) huEq⟩
  have hinjφ : Set.InjOn φ (U ∩ V : Finset (Pair n Y)) := fun p₁ hp₁ p₂ hp₂ hEq ↦ by
    have hx₁ := hnotMem p₁ (Finset.mem_union_left V (Finset.mem_inter.mp hp₁).1)
    have hx₂ := hnotMem p₂ (Finset.mem_union_left V (Finset.mem_inter.mp hp₂).1)
    have hXeq : p₁.1 = p₂.1 := by
      have h2 := congrArg (fun S ↦ Finset.erase S xStar) (congrArg Sigma.fst hEq)
      simpa [φ, extPair, Finset.erase_insert hx₁, Finset.erase_insert hx₂] using h2
    rcases p₁ with ⟨X₁, s₁⟩; rcases p₂ with ⟨X₂, s₂⟩; dsimp at hXeq; subst hXeq
    have hfun := eq_of_heq (Sigma.mk.inj hEq).2; congr 1; funext t
    have ht_eq := congrFun hfun ⟨t.1, Finset.mem_insert_of_mem t.2⟩
    dsimp [φ, extPair] at ht_eq; split_ifs at ht_eq with h
    · exact False.elim (hx₁ (h ▸ t.2))
    · exact ht_eq
  have hdisj : Disjoint (U ∪ V) ((U ∩ V).image φ) := Finset.disjoint_left.mpr fun q hqUV hqImg ↦ by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hqImg
    exact hnotMem _ hqUV (Finset.mem_insert_self xStar p.1)
  calc 2 * k ≤ U.card + V.card := by omega
    _ = (U ∪ V).card + ((U ∩ V).image φ).card := by
        rw [← Finset.card_union_add_card_inter U V, Finset.card_image_of_injOn hinjφ]
    _ = ((U ∪ V) ∪ (U ∩ V).image φ).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (shatteredFinset α Xtilde G).card :=
      Finset.card_le_card (Finset.union_subset hUVsub himg_sub)

private def hSeq (l M r : ℕ) : ℕ := 2 * (2 * l * M ^ 2) ^ r

private lemma shattersAtLeast_pow_two {Y : Type*} [Fintype Y] [Nonempty Y] [PseudoMetricSpace Y]
    {α : ℝ} (hα : 0 < α) {n : ℕ} (F_restr : Finset (Fin n → Y)) :
    ∀ r l : ℕ, r + 1 ≤ l → ShattersAtLeast α F_restr (hSeq l (Fintype.card Y) r) l (2 ^ r) := by
  intro r; induction r with
  | zero => intro l _; simpa [hSeq] using shattersAtLeast_two α F_restr l
  | succ r ih =>
    intro l hl; obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    let M := Fintype.card Y; let m := (2 * l' * M ^ 2) ^ r
    have hMpos : 0 < M := Fintype.card_pos; have hlpos : 0 < l' := by omega
    have hstep := shattersAtLeast_step hα F_restr (Nat.pow_pos (by positivity)) (ih l' (by omega))
    have hle : 4 * (l' + 1) * M ^ 2 * m ≤ hSeq (l' + 1) M (r + 1) := by
      have hpow : (2 * l' * M ^ 2) ^ r ≤ (2 * (l' + 1) * M ^ 2) ^ r :=
        Nat.pow_le_pow_left (by nlinarith) r
      calc 4 * (l' + 1) * M ^ 2 * m = 2 * (2 * (l' + 1) * M ^ 2) * m := by ring
        _ ≤ 2 * (2 * (l' + 1) * M ^ 2) * (2 * (l' + 1) * M ^ 2) ^ r := Nat.mul_le_mul_left _ hpow
        _ = hSeq (l' + 1) M (r + 1) := by simp [hSeq, pow_succ]; ring
    simpa [pow_succ, mul_comm 2 (2 ^ r)] using shattersAtLeast_mono_h hle hstep

private lemma log_hSeq_le {M d n : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (h4 : 4 * (d : ℝ) * Real.log (Real.exp 1 * n * M) ≤ (n : ℝ)) :
    let B := ∑ i ∈ Finset.range (d + 1), n.choose i * M ^ (2 * i)
    let r := Nat.log 2 B + 1
    r + 1 ≤ n ∧
      Real.log ((hSeq n M r : ℕ) : ℝ) ≤ 16 * (d : ℝ) * (Real.log (Real.exp 1 * n * M)) ^ 2 := by
  intro B r; set L : ℝ := Real.log (Real.exp 1 * n * M)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNM1 : 1 ≤ (n : ℝ) * M := by nlinarith
  have hL1 : 1 ≤ L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])
  have hdn : d ≤ n := by exact_mod_cast (by nlinarith : (d : ℝ) ≤ n)
  have hNM4 : (4 : ℝ) ≤ n * M := by nlinarith
  have hL2 : 2 < L := by
    have hpow_lt : Real.exp 1 ^ 2 < Real.exp 1 * n * M := by
      have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 1 ^ 2 < 3 * Real.exp 1 := by nlinarith [Real.exp_pos 1]
        _ ≤ Real.exp 1 * (n * M) := by nlinarith [Real.exp_pos 1]
        _ = Real.exp 1 * n * M := by ring
    simpa [L, Real.log_pow] using Real.log_lt_log (by positivity) hpow_lt
  have hB1 : 1 ≤ B := by
    simpa using Finset.single_le_sum (f := fun i ↦ n.choose i * M ^ (2 * i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos d))
  have hB_le : (B : ℝ) ≤ (Real.exp 1 * n * M) ^ (2 * d) := by
    have hsum : B ≤ (∑ i ∈ Finset.range (d + 1), n.choose i) * M ^ (2 * d) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM (by have := Finset.mem_range.mp hi; omega))
    have hsumR : (B : ℝ) ≤ (∑ i ∈ Finset.range (d + 1), (n.choose i : ℝ)) * (M : ℝ) ^ (2 * d) := by
      exact_mod_cast hsum
    have hbase : Real.exp 1 * n * M ^ 2 / d ≤ (Real.exp 1 * n * M) ^ 2 := by
      have hdiv : Real.exp 1 * n * M ^ 2 / d ≤ Real.exp 1 * n * M ^ 2 :=
        div_le_self (by positivity) hd1
      have h1en : 1 ≤ Real.exp 1 * n := by nlinarith [Real.one_le_exp zero_le_one]
      nlinarith
    calc (B : ℝ) ≤ (Real.exp 1 * n / d) ^ d * (M : ℝ) ^ (2 * d) :=
          hsumR.trans (mul_le_mul_of_nonneg_right
            (sum_choose_le_exp_mul_div_pow hd hdn) (by positivity))
      _ = (Real.exp 1 * n * M ^ 2 / d) ^ d := by rw [pow_mul, ← mul_pow, div_mul_eq_mul_div]
      _ ≤ ((Real.exp 1 * n * M) ^ 2) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = (Real.exp 1 * n * M) ^ (2 * d) := by rw [← pow_mul]
  have hlogB : Real.log (B : ℝ) ≤ 2 * d * L := by
    simpa [L, Real.log_pow, mul_assoc] using Real.log_le_log (by exact_mod_cast hB1) hB_le
  have hlog2B : (Nat.log 2 B : ℝ) ≤ 3 * d * L := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 B) ≤ B := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : B ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow; rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 B)]
  have hr_lt : (r : ℝ) + 1 < 4 * d * L := by
    have : (r : ℝ) = (Nat.log 2 B : ℝ) + 1 := by simp [r]
    nlinarith
  refine ⟨by exact_mod_cast (lt_of_lt_of_le hr_lt h4).le, ?_⟩
  have hSeq_le : ((hSeq n M r : ℕ) : ℝ) ≤ (Real.exp 1 * n * M) ^ (2 * r + 1) := by
    have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hbase2 : (2 : ℝ) * n * M ^ 2 ≤ (Real.exp 1 * n * M) ^ 2 :=
      calc (2 : ℝ) * n * M ^ 2 ≤ 4 * n ^ 2 * M ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = (2 * (n : ℝ) * M) ^ 2 := by ring
        _ ≤ (Real.exp 1 * n * M) ^ 2 := by gcongr
    calc ((hSeq n M r : ℕ) : ℝ) = 2 * ((2 : ℝ) * n * M ^ 2) ^ r := by simp [hSeq]
      _ ≤ (Real.exp 1 * n * M) * ((Real.exp 1 * n * M) ^ 2) ^ r :=
        mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity) hbase2 r)
          (by positivity) (by positivity)
      _ = (Real.exp 1 * n * M) ^ (2 * r + 1) := by rw [← pow_mul, pow_add, pow_one, mul_comm]
  have hpos : (0 : ℝ) < ((hSeq n M r : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by norm_num) (Nat.pow_pos (by positivity))
  have hlog_hSeq : Real.log ((hSeq n M r : ℕ) : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) * L := by
    simpa [L, Real.log_pow] using Real.log_le_log hpos hSeq_le
  have h2r : ((2 * r + 1 : ℕ) : ℝ) ≤ 16 * d * L := by push_cast; nlinarith
  exact hlog_hSeq.trans ((mul_le_mul_of_nonneg_right h2r (by linarith)).trans_eq (by ring))

private lemma log_nonseqCoveringNumber_zero_le {X Y : Type*} [PseudoMetricSpace Y] [Fintype Y]
    {F : Set (X → Y)} {d : ℕ} (hd : nonseqGappedDim F 0 ≤ d) {n : ℕ} (hn : 1 ≤ n)
    (hM : 1 ≤ Fintype.card Y) (hf₀ : F.Nonempty) (x : Fin n → X) :
    nonseqCoveringNumber F x 0 ≠ ⊤ ∧
      Real.log ((nonseqCoveringNumber F x 0).toNat : ℝ) ≤
        16 * (d : ℝ) * (Real.log (Real.exp 1 * n * Fintype.card Y)) ^ 2 := by
  classical
  obtain ⟨f₀, hf₀_mem⟩ := hf₀; let S : Finset X := Finset.univ.image x
  have hScard : S.card ≤ d := by
    let k := S.card; let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let x' : Fin k → X := fun j ↦ (e j).1
    have hshat : NonseqGappedShatters F 0 k x' := nonseqGappedShatters_iff.mpr
      ⟨fun _ _ hEq ↦ e.injective (Subtype.ext hEq), fun j ↦ (f₀ (x' j), f₀ (x' j)),
        fun _ ↦ dist_nonneg, fun ε ↦ ⟨f₀, hf₀_mem, fun j ↦ by cases ε j <;> rfl⟩⟩
    by_contra! hgt
    exact (nonseqGappedDim_le_nat_iff.mp hd)
      (HasNonseqGappedDimGe.anti_dim hgt (hasNonseqGappedDimGe_iff.mpr ⟨x', hshat⟩))
  let V : Finset (Fin n → Y) := (Finset.univ : Finset (S → Y)).image
    fun g t ↦ g ⟨x t, Finset.mem_image_of_mem x (Finset.mem_univ t)⟩
  have hcov : IsNonseqCover F x 0 V := isNonseqCover_iff.mpr fun f _ ↦
    ⟨fun t ↦ f (x t), Finset.mem_image.mpr ⟨fun z ↦ f z.1, Finset.mem_univ _, rfl⟩, fun _ ↦ by simp⟩
  let M := Fintype.card Y
  have hVcard : V.card ≤ M ^ d := Finset.card_image_le.trans <| by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]; exact Nat.pow_le_pow_right hM hScard
  obtain ⟨hne, hlog⟩ := log_toNat_le_of_le_nat (Nat.one_le_pow d M hM)
    ((nonseqCoveringNumber_le_card hcov).trans (Nat.cast_le.mpr hVcard))
  refine ⟨hne, hlog.trans ?_⟩
  set L : ℝ := Real.log (Real.exp 1 * n * M)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hen : 1 ≤ Real.exp 1 * n := by nlinarith [Real.one_le_exp zero_le_one]
  have hL1 : 1 ≤ L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])
  have hlogM : Real.log M ≤ L := Real.log_le_log (by positivity) (by nlinarith)
  rw [Nat.cast_pow, Real.log_pow]
  have := Real.log_nonneg hM1
  exact (mul_le_mul_of_nonneg_left (by nlinarith : Real.log M ≤ 16 * L ^ 2)
    (Nat.cast_nonneg d)).trans_eq (by ring)

/-- **Finite-Alphabet Gapped Covering Bound**: for any finite pseudometric alphabet $Y$, function
class $F \subseteq (X \to Y)$, scale $\alpha \ge 0$, and $d \ge d_{\mathrm{non}}(F, \alpha)$, the
covering number on any sample $x : \mathrm{Fin}\,n \to X$ is finite and satisfies
$\log \mathcal{N}_\infty(F, x, \alpha) \le 16 d \log^2(e n |Y|)$. -/
theorem log_nonseqCoveringNumber_le {X Y : Type*} [PseudoMetricSpace Y] [Fintype Y]
    (F : Set (X → Y)) {α : ℝ} (hα : 0 ≤ α) {d : ℕ} (hd : nonseqGappedDim F α ≤ d)
    {n : ℕ} (x : Fin n → X) :
    nonseqCoveringNumber F x α ≠ ⊤ ∧
      Real.log ((nonseqCoveringNumber F x α).toNat : ℝ) ≤
        16 * (d : ℝ) * (Real.log (Real.exp 1 * n * Fintype.card Y)) ^ 2 := by
  classical
  let _ : DecidableEq Y := Classical.decEq Y; let M := Fintype.card Y
  have hrhs_nonneg : 0 ≤ 16 * (d : ℝ) * (Real.log (Real.exp 1 * n * M)) ^ 2 := by positivity
  have h0_le : Real.log ((1 : ℕ) : ℝ) ≤ 16 * (d : ℝ) * (Real.log (Real.exp 1 * n * M)) ^ 2 := by
    simpa using hrhs_nonneg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hne, hlog⟩ := log_toNat_le_of_le_nat le_rfl (nonseqCoveringNumber_zero_le_one F x α)
    exact ⟨hne, hlog.trans h0_le⟩
  rcases eq_empty_or_nonempty F with rfl | ⟨f₀, hf₀⟩
  · exact ⟨by simp, by simpa [M] using hrhs_nonneg⟩
  have _ : Nonempty Y := ⟨f₀ (x ⟨0, hn⟩)⟩; have hM : 1 ≤ M := Fintype.card_pos
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact log_nonseqCoveringNumber_zero_le hd hn hM ⟨f₀, hf₀⟩ x
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hcov : IsNonseqCover F x α {fun t ↦ f₀ (x t)} := isNonseqCover_iff.mpr fun f hf ↦ by
      refine ⟨fun t ↦ f₀ (x t), Finset.mem_singleton_self _, fun t ↦ ?_⟩
      by_contra! hlt
      have hshat : NonseqGappedShatters F α 1 (fun _ ↦ x t) := nonseqGappedShatters_iff.mpr
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ (f₀ (x t), f (x t)), fun _ ↦ hlt.le, fun ε ↦ by
          cases hb : ε 0
          · refine ⟨f₀, hf₀, fun u ↦ ?_⟩; obtain rfl : u = 0 := Subsingleton.elim _ _; simp [hb]
          · refine ⟨f, hf, fun u ↦ ?_⟩; obtain rfl : u = 0 := Subsingleton.elim _ _; simp [hb]⟩
      exact (nonseqGappedDim_le_nat_iff.mp hd)
        (hasNonseqGappedDimGe_iff.mpr ⟨fun _ ↦ x t, hshat⟩)
    obtain ⟨hne, hlog⟩ := log_toNat_le_of_le_nat le_rfl
      (by simpa using nonseqCoveringNumber_le_card hcov)
    exact ⟨hne, hlog.trans h0_le⟩
  set L : ℝ := Real.log (Real.exp 1 * n * M)
  by_cases h4 : 4 * (d : ℝ) * L < (n : ℝ)
  · let F_restr : Finset (Fin n → Y) := Finset.univ.filter fun u ↦ ∃ f ∈ F, (fun t ↦ f (x t)) = u
    have hrestr : ∀ f ∈ F, (fun t ↦ f (x t)) ∈ F_restr :=
      fun f hf ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, rfl⟩
    have hrestr_mem : ∀ u ∈ F_restr, ∃ f ∈ F, (fun t ↦ f (x t)) = u :=
      fun u hu ↦ (Finset.mem_filter.mp hu).2
    obtain ⟨U, hUF, hsep, hcov⟩ := exists_sep_cover hα_pos x hrestr
    let B := ∑ i ∈ Finset.range (d + 1), n.choose i * M ^ (2 * i); let r := Nat.log 2 B + 1
    obtain ⟨hrn, hlog_le⟩ := log_hSeq_le hM hdpos hn h4.le
    have hUcard : U.card ≤ hSeq n M r := by
      by_contra! hgt
      have hshatAt := shattersAtLeast_mono_h hgt.le (shattersAtLeast_pow_two hα_pos F_restr r n hrn)
      have h2r_le := hshatAt Finset.univ (by simp) U hUF rfl (by simpa using hsep)
      have hshat_le : (shatteredFinset α Finset.univ U).card ≤ B :=
        card_shatteredFinset_le hα_pos hd x hUF hrestr_mem
      exact not_le.mpr (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) B) (h2r_le.trans hshat_le)
    obtain ⟨hne, hlog⟩ := log_toNat_le_of_le_nat
      (Nat.mul_pos (by norm_num) (Nat.pow_pos (by positivity)))
      ((nonseqCoveringNumber_le_card hcov).trans (Nat.cast_le.mpr hUcard))
    exact ⟨hne, hlog.trans hlog_le⟩
  · have hn_le : (n : ℝ) ≤ 4 * (d : ℝ) * L := not_lt.mp h4
    have hlogM : Real.log M ≤ L := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hen : 1 ≤ Real.exp 1 * n := by nlinarith [Real.one_le_exp zero_le_one]
      exact Real.log_le_log (by exact_mod_cast hM) (by nlinarith)
    have hlogMn : Real.log ((M ^ n : ℕ) : ℝ) ≤ 16 * (d : ℝ) * L ^ 2 := by
      rw [Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ M); nlinarith
    obtain ⟨hne, hlog⟩ := log_toNat_le_of_le_nat (Nat.one_le_pow n M hM)
      (nonseqCoveringNumber_le_card_pow F x hα_pos.le)
    exact ⟨hne, hlog.trans hlogMn⟩

end FiniteAlphabetCovering

/-! ### 3. Real-Valued Gapped Covering Bounds -/

section RealGappedCovering

variable {X : Type*}

/-- **Real-Valued Non-Sequential Gapped Covering Bound via a Finite Net**: if $c$ is a
pseudometric on $[-1, 1]$, $u : \mathrm{Fin}\,M \to [-1, 1]$ is a $\beta$-net of $[-1, 1]$ under
$c$, $F \subseteq (X \to [-1, 1])$, $\alpha \ge 0$, and $d_{\mathrm{non}}(F, \alpha, \beta) \le d$,
then $\mathcal{N}_{c, \infty}(F, x, \alpha + \beta)$ is finite and its logarithm is at most
$16 d \log^2(e n M)$. -/
theorem log_nonseqRealCoveringNumber_le_of_net {c : ℝ → ℝ → ℝ}
    (hc_self : ∀ y ∈ Set.Icc (-1 : ℝ) 1, c y y = 0)
    (hc_symm : ∀ y z, y ∈ Set.Icc (-1 : ℝ) 1 → z ∈ Set.Icc (-1 : ℝ) 1 → c y z = c z y)
    (hc_tri : ∀ y z w, y ∈ Set.Icc (-1 : ℝ) 1 → z ∈ Set.Icc (-1 : ℝ) 1 →
      w ∈ Set.Icc (-1 : ℝ) 1 → c y w ≤ c y z + c z w)
    {F : Set (X → ℝ)} (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {α β : ℝ} (hα : 0 ≤ α)
    {M : ℕ} (u : Fin M → ℝ) (hu_mem : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1)
    (hu_net : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ i, c y (u i) ≤ β)
    {d : ℕ} (hd : nonseqRealGappedDim c F α β ≤ d) {n : ℕ} (x : Fin n → X) :
    nonseqRealCoveringNumber c F x (α + β) ≠ ⊤ ∧
      Real.log ((nonseqRealCoveringNumber c F x (α + β)).toNat : ℝ) ≤
        16 * (d : ℝ) * (Real.log (Real.exp 1 * n * M)) ^ 2 := by
  classical
  let pm : PseudoMetricSpace (Fin M) :=
    { dist := fun a b ↦ c (u a) (u b), dist_self := fun a ↦ hc_self _ (hu_mem a)
      dist_comm := fun a b ↦ hc_symm _ _ (hu_mem a) (hu_mem b)
      dist_triangle := fun a b w ↦ hc_tri _ _ _ (hu_mem a) (hu_mem b) (hu_mem w)
      edist_dist := fun _ _ ↦ rfl }
  let barF : Set (X → Fin M) := { g | ∃ f ∈ F, ∀ z, c (f z) (u (g z)) ≤ β }
  have hdim_le : nonseqGappedDim (Y := Fin M) barF α ≤ d := by
    refine le_trans ?_ hd; rw [nonseqGappedDim_def]
    refine sSup_le fun _ ⟨k, hEq, hx⟩ ↦ hEq ▸ ?_
    obtain ⟨x', hx'⟩ := hasNonseqGappedDimGe_iff.mp hx
    obtain ⟨hinj, s_bar, hs_bar, hreal⟩ := nonseqGappedShatters_iff.mp hx'
    refine (hasNonseqRealGappedDimGe_iff.mpr
      ⟨x', nonseqRealGappedShatters_iff.mpr ?_⟩).le_nonseqRealGappedDim
    refine ⟨hinj, fun t ↦ (u (s_bar t).1, u (s_bar t).2),
      fun _ ↦ ⟨hu_mem _, hu_mem _⟩, fun t ↦ hs_bar t, fun ε ↦ ?_⟩
    obtain ⟨g, ⟨f, hf, hfg⟩, hEqg⟩ := hreal ε; refine ⟨f, hf, fun t ↦ ?_⟩
    simpa [hEqg t, apply_ite u] using hfg (x' t)
  obtain ⟨hne_bar, hcov_bound⟩ := log_nonseqCoveringNumber_le (Y := Fin M) barF hα hdim_le x
  rw [Fintype.card_fin] at hcov_bound
  have hreal_le : nonseqRealCoveringNumber c F x (α + β) ≤
      nonseqCoveringNumber (Y := Fin M) barF x α := by
    rw [nonseqCoveringNumber_def (Y := Fin M) barF x α]
    refine le_sInf fun _ ⟨V_bar, hV_eq, hV_bar⟩ ↦ hV_eq ▸ ?_
    rw [isNonseqCover_iff] at hV_bar
    let lift : (Fin n → Fin M) → (Fin n → ℝ) := fun v t ↦ u (v t)
    have hV_cov : IsNonseqRealCover c F x (α + β) (V_bar.image lift) := isNonseqRealCover_iff.mpr
      ⟨fun v hv t ↦ by obtain ⟨v_bar, _, rfl⟩ := Finset.mem_image.mp hv; exact hu_mem (v_bar t),
       fun f hf ↦ by
        let g : X → Fin M := fun z ↦ (hu_net (f z) (hF f hf z)).choose
        obtain ⟨v_bar, hv_bar, hdist_bar⟩ :=
          hV_bar g ⟨f, hf, fun z ↦ (hu_net (f z) (hF f hf z)).choose_spec⟩
        refine ⟨lift v_bar, Finset.mem_image_of_mem lift hv_bar, fun t ↦ ?_⟩
        have htri := hc_tri (f (x t)) (u (g (x t))) (u (v_bar t))
          (hF f hf (x t)) (hu_mem _) (hu_mem _)
        have h1 : c (f (x t)) (u (g (x t))) ≤ β :=
          (hu_net (f (x t)) (hF f hf (x t))).choose_spec
        have h2 : c (u (g (x t))) (u (v_bar t)) ≤ α := hdist_bar t
        dsimp only [lift]; linarith⟩
    exact (nonseqRealCoveringNumber_le_card hV_cov).trans (Nat.cast_le.mpr Finset.card_image_le)
  have hne_real : nonseqRealCoveringNumber c F x (α + β) ≠ ⊤ :=
    ne_top_of_le_ne_top hne_bar hreal_le
  let N := (nonseqCoveringNumber (Y := Fin M) barF x α).toNat
  have hle_N : nonseqRealCoveringNumber c F x (α + β) ≤ N :=
    hreal_le.trans_eq (ENat.natCast_toNat hne_bar).symm
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hzero : nonseqRealCoveringNumber c F x (α + β) = 0 := by
      rw [hN0, Nat.cast_zero] at hle_N; exact le_antisymm hle_N bot_le
    exact ⟨hne_real, by simpa [hzero, N, hN0] using hcov_bound⟩
  · exact ⟨hne_real, (log_toNat_le_of_le_nat hNpos hle_N).2.trans hcov_bound⟩

private lemma exists_euclid_net {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2) :
    ∃ (M : ℕ) (u : Fin M → ℝ), 1 ≤ M ∧ (∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ i, |y - u i| ≤ β) ∧ (M : ℝ) ≤ 2 / β := by
  let M : ℕ := Nat.floor (2 / β)
  have hM : 1 ≤ M := Nat.le_floor (by simpa using (one_le_div hβ0).mpr hβ2)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1M_le : 1 / (M : ℝ) ≤ β := by
    have hlt : 2 / β < 2 * M := (Nat.lt_floor_add_one (2 / β)).trans_le
      (by exact_mod_cast (by omega : M + 1 ≤ 2 * M))
    rw [div_lt_iff₀ hβ0] at hlt; rw [div_le_iff₀ hMpos]; nlinarith
  let u : Fin M → ℝ := fun i ↦ -1 + (2 * (i.val : ℝ) + 1) / (M : ℝ)
  refine ⟨M, u, hM, fun i ↦ ?_, fun y hy ↦ ?_, Nat.floor_le (by positivity)⟩
  · have hiM : (i.val : ℝ) + 1 ≤ M := by exact_mod_cast i.isLt
    have hdiv_pos : 0 ≤ (2 * (i.val : ℝ) + 1) / (M : ℝ) := by positivity
    have hdiv_le : (2 * (i.val : ℝ) + 1) / (M : ℝ) ≤ 2 := by rw [div_le_iff₀ hMpos]; linarith
    exact ⟨by linarith, by linarith⟩
  · let z : ℝ := (y + 1) * M / 2
    have hz0 : 0 ≤ z := mul_nonneg (mul_nonneg (by linarith [hy.1]) hMpos.le) (by norm_num)
    have hzM : z ≤ M := by
      calc (y + 1) * M / 2 ≤ (1 + 1) * M / 2 := by gcongr; exact hy.2
        _ = M := by ring
    let k : ℕ := min (Nat.floor z) (M - 1)
    have hkM : k < M := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM zero_lt_one)
    refine ⟨⟨k, hkM⟩, ?_⟩
    have hzk : |z - ((k : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      by_cases hfl : Nat.floor z ≤ M - 1
      · have hk_eq : k = Nat.floor z := min_eq_left hfl
        have h1 : (k : ℝ) ≤ z := hk_eq ▸ Nat.floor_le hz0
        have h2 : z < (k : ℝ) + 1 := hk_eq ▸ Nat.lt_floor_add_one z
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hMz : (M : ℝ) ≤ z :=
          (by exact_mod_cast (by omega : M ≤ Nat.floor z) : (M : ℝ) ≤ Nat.floor z).trans
            (Nat.floor_le hz0)
        have hk_eq : k = M - 1 := min_eq_right (by omega)
        have hkR : (k : ℝ) = M - 1 := by rw [hk_eq, Nat.cast_sub hM, Nat.cast_one]
        rw [le_antisymm hzM hMz, hkR]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff : y - u ⟨k, hkM⟩ = (2 / (M : ℝ)) * (z - ((k : ℝ) + 1 / 2)) := by
      dsimp [u, z]; field_simp [hMpos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity)]
    exact ((mul_le_mul_of_nonneg_left hzk (by positivity)).trans_eq (by ring)).trans h1M_le

/-- **Real-Valued Non-Sequential Gapped Covering Bound (Euclidean Metric)**: for any function
class $F \subseteq (X \to [-1, 1])$, scales $\alpha, \beta > 0$, and
$d \ge d_{\mathrm{non}}(F, \alpha, \beta)$ under $|a - b|$, the covering number on any sample
$x : \mathrm{Fin}\,n \to X$ at scale $\alpha + \beta$ is finite and satisfies
$\log \mathcal{N}_\infty(F, x, \alpha + \beta) \le 16 d \log^2(2 e n / \beta)$. -/
theorem log_nonseqRealCoveringNumber_le {F : Set (X → ℝ)}
    (hF : ∀ f ∈ F, ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {d : ℕ} (hd : nonseqRealGappedDim (fun a b ↦ |a - b|) F α β ≤ d) {n : ℕ} (x : Fin n → X) :
    nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β) ≠ ⊤ ∧
      Real.log ((nonseqRealCoveringNumber (fun a b ↦ |a - b|) F x (α + β)).toNat : ℝ) ≤
        16 * (d : ℝ) * (Real.log (2 * Real.exp 1 * n / β)) ^ 2 := by
  have hrhs_nonneg : 0 ≤ 16 * (d : ℝ) * (Real.log (2 * Real.exp 1 * n / β)) ^ 2 := by positivity
  by_cases hβ2 : β ≤ 2
  · obtain ⟨M, u, hM, hu_mem, hu_net, hM_le⟩ := exists_euclid_net hβ hβ2
    obtain ⟨hne, hnet⟩ := log_nonseqRealCoveringNumber_le_of_net (c := fun a b ↦ |a - b|)
      (fun y _ ↦ by simp) (fun y z _ _ ↦ abs_sub_comm y z) (fun y z w _ _ _ ↦ abs_sub_le y z w)
      hF hα.le u hu_mem hu_net hd x
    refine ⟨hne, hnet.trans ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hen : 1 ≤ Real.exp 1 * n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.one_le_exp zero_le_one]
      have h1Mn : 1 ≤ Real.exp 1 * n * M := by
        have : (1 : ℝ) ≤ M := by exact_mod_cast hM
        nlinarith
      have harg_le : Real.exp 1 * n * M ≤ 2 * Real.exp 1 * n / β :=
        (mul_le_mul_of_nonneg_left hM_le (by positivity)).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [Real.log_nonneg h1Mn, Real.log_le_log (by positivity) harg_le])
          (Real.log_le_log (by positivity) harg_le)) (by positivity)
  · let v₀ : Fin n → ℝ := fun _ ↦ 0
    have hcov : IsNonseqRealCover (fun a b ↦ |a - b|) F x (α + β) {v₀} :=
      isNonseqRealCover_iff.mpr
        ⟨fun v hv _ ↦ by rw [Finset.mem_singleton.mp hv]; norm_num,
         fun f hf ↦ ⟨v₀, Finset.mem_singleton_self _, fun t ↦ by
           have hfx := hF f hf (x t)
           have habs : |f (x t) - 0| ≤ 1 := by simpa using abs_le.mpr ⟨hfx.1, hfx.2⟩
           linarith [not_le.mp hβ2]⟩⟩
    obtain ⟨hne, hlog⟩ := log_toNat_le_of_le_nat le_rfl
      (by simpa using nonseqRealCoveringNumber_le_card hcov)
    exact ⟨hne, hlog.trans (by simpa using hrhs_nonneg)⟩

end RealGappedCovering

end Papers.arxiv_2509_20618
