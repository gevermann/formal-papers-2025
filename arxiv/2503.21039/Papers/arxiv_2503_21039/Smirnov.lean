module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héctor A. Chang-Lara and Sergio D. Zapeta-Tzul, "A dynamic model of congestion",
arXiv:2503.21039, https://arxiv.org/abs/2503.21039v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2503_21039.Basic
public import Papers.arxiv_2503_21039.GeodesicWardrop

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2503_21039.Poincare

/-!
# Beckmann Problem and the Smirnov Decomposition

Formalization of Sections 3.1–3.2 of Chang-Lara and Zapeta-Tzul, "A dynamic model of congestion"
(`arXiv:2503.21039`), establishing the divergence–marginal identity, the Smirnov decomposition of
nonnegative flows into simple-path profiles, the equivalence between the Beckmann problem and
potential flow optimization over `PiDiv M`, and the characterization of divergence-constrained
coupling sets.

## Main declarations

* Beckmann problem and divergence couplings (Section 3.1):
  `Papers.arxiv_2503_21039.BeckmannMinimizers`, `PiDiv`, `piDiv_subset_probDistSet`,
  `isClosed_piDiv`, `isCompact_piDiv`, `convex_piDiv`,
  `piCouplings_subset_piDiv_singleton`, `piCouplings_eq_piDiv_singleton_of_disjoint`,
  `iUnion_piCouplings_posPart_negPart_subset`, `iUnion_piCouplings_posPart_negPart_eq_of_subset`,
  `iUnion_piCouplings_posPart_negPart_eq_iff`, `lem_pi_literal_counterexample`.
* Divergence–marginal identity and infimal comparison (Section 3.1): `divFlow_edgeFlow`,
  `mem_feasibleProfiles_piDiv_iff`, `sInf_beckmann_le_sInf_profile`.
* Smirnov decomposition (Section 3.2): `exists_pos_walk_of_divFlow_pos`,
  `exists_pos_walk_of_divFlow_neg`, `smirnov_decomposition`.
* Beckmann–Wardrop optimization equivalence and coupling characterization (Section 3.1):
  `beckmann_equiv_opt`, `exists_piDiv_eq_iff`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.21039v1`, Sections 3.1–3.2,
lines 581–841):
* Lines 586–601: `BeckmannMinimizers`, `PiDiv`.
* Lines 603–621: `piCouplings_subset_piDiv_singleton`,
  `piCouplings_eq_piDiv_singleton_of_disjoint`, `iUnion_piCouplings_posPart_negPart_subset`,
  `iUnion_piCouplings_posPart_negPart_eq_of_subset`, `iUnion_piCouplings_posPart_negPart_eq_iff`,
  `lem_pi_literal_counterexample`.
* Lines 625–664: `divFlow_edgeFlow`,
  `mem_feasibleProfiles_piDiv_iff`, `sInf_beckmann_le_sInf_profile`.
* Lines 668–752: `beckmann_equiv_opt`,
  `exists_piDiv_eq_iff`.
* Lines 686–692 and 758–841 (`\label{lem:aux}`, Remark):
  `exists_pos_walk_of_divFlow_pos`, `exists_pos_walk_of_divFlow_neg`, `smirnov_decomposition`.

## Standing conventions

As in Section 2.2, `divFlow_edgeFlow` (`lem:pitodiv`) carries the `HasFiniteFlow` guard for
multiplicity-weighted `edgeFlow`.

## Formalization Notes

In Section 3.1, `\label{lem:pi}` (line 610) states that
`⋃_{f ∈ M} Π(f⁺, f⁻) = Π(G, M)` if and only if `M ⊆ {f | f⁺, f⁻ ∈ 𝒫(N)}`. When `M` contains a
vector `f` outside the range of `γ ↦ π⁻[γ] - π⁺[γ]` on `𝒫(N × N)` (for instance
`M = {fun x ↦ if x = 0 then 2 else -2}` on `Fin 2`), both sides can be empty and equal while
`M ⊈ {f | f⁺, f⁻ ∈ 𝒫(N)}` (`lem_pi_literal_counterexample`). The sharp necessary and sufficient
condition restricts the implication to `f ∈ M` realized as `π⁻[γ] - π⁺[γ]` for some
`γ ∈ 𝒫(N × N)` (`iUnion_piCouplings_posPart_negPart_eq_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21039

open Filter Finset Function Set TauCeti

/-! ### 1. Beckmann Problem and Divergence Couplings (Section 3.1) -/

section BeckmannAndPiDiv
variable {V : Type*}

/-- Solution set `BP(G, M, H)` of the Beckmann problem: nonnegative flows `i ∈ orthant (Edge G)`
satisfying `divFlow i ∈ M` that minimize `H`. -/
def BeckmannMinimizers [Fintype V] (G : Digraph V) (M : Set (V → ℝ))
    (H : (Edge G → ℝ) → ℝ) : Set (Edge G → ℝ) :=
  {i ∈ orthant (Edge G) | divFlow i ∈ M ∧ IsMinOn H {j ∈ orthant (Edge G) | divFlow j ∈ M} i}

theorem beckmannMinimizers_def [Fintype V] (G : Digraph V) (M : Set (V → ℝ))
    (H : (Edge G → ℝ) → ℝ) :
    BeckmannMinimizers G M H =
      {i ∈ orthant (Edge G) |
        divFlow i ∈ M ∧ IsMinOn H {j ∈ orthant (Edge G) | divFlow j ∈ M} i} := rfl

@[simp, grind =] theorem mem_beckmannMinimizers_iff [Fintype V] {G : Digraph V}
    {M : Set (V → ℝ)} {H : (Edge G → ℝ) → ℝ} {i : Edge G → ℝ} :
    i ∈ BeckmannMinimizers G M H ↔
      i ∈ orthant (Edge G) ∧ divFlow i ∈ M ∧
        IsMinOn H {j ∈ orthant (Edge G) | divFlow j ∈ M} i := Iff.rfl

/-- Divergence coupling set `Π(G, M) = {γ ∈ ProbDistSet (V × V) | margSrc γ - margDst γ ∈ M}`. -/
def PiDiv [Fintype V] (M : Set (V → ℝ)) : Set (V × V → ℝ) :=
  {γ ∈ ProbDistSet (V × V) | margSrc γ - margDst γ ∈ M}

theorem piDiv_def [Fintype V] (M : Set (V → ℝ)) :
    PiDiv M = {γ ∈ ProbDistSet (V × V) | margSrc γ - margDst γ ∈ M} := rfl

@[simp, grind =] theorem mem_piDiv_iff [Fintype V] {M : Set (V → ℝ)} {γ : V × V → ℝ} :
    γ ∈ PiDiv M ↔ γ ∈ ProbDistSet (V × V) ∧ margSrc γ - margDst γ ∈ M := Iff.rfl

/-- Every coupling in `PiDiv M` is a probability distribution on `V × V`. -/
theorem piDiv_subset_probDistSet [Fintype V] (M : Set (V → ℝ)) :
    PiDiv M ⊆ ProbDistSet (V × V) := fun _ h ↦ h.1

/-- `PiDiv M` is closed whenever `M` is closed. -/
theorem isClosed_piDiv [Fintype V] {M : Set (V → ℝ)} (hM : IsClosed M) :
    IsClosed (PiDiv M) := by
  have heq : PiDiv M = ProbDistSet (V × V) ∩ (fun γ : V × V → ℝ ↦ margSrc γ - margDst γ) ⁻¹' M :=
    rfl
  rw [heq]
  exact isCompact_probDistSet.isClosed.inter
    (hM.preimage (continuous_margSrc.sub continuous_margDst))

/-- `PiDiv M` is compact whenever `M` is closed. -/
theorem isCompact_piDiv [Fintype V] {M : Set (V → ℝ)} (hM : IsClosed M) :
    IsCompact (PiDiv M) :=
  isCompact_probDistSet.of_isClosed_subset (isClosed_piDiv hM) (piDiv_subset_probDistSet M)

/-- `PiDiv M` is convex whenever `M` is convex. -/
theorem convex_piDiv [Fintype V] {M : Set (V → ℝ)} (hM : Convex ℝ M) :
    Convex ℝ (PiDiv M) := by
  rintro γ₁ h₁ γ₂ h₂ a b ha hb hab
  refine ⟨convex_probDistSet (V × V) h₁.1 h₂.1 ha hb hab, ?_⟩
  have hlin : margSrc (a • γ₁ + b • γ₂) - margDst (a • γ₁ + b • γ₂) =
      a • (margSrc γ₁ - margDst γ₁) + b • (margSrc γ₂ - margDst γ₂) := by
    ext x; simp only [margSrc_add, margSrc_smul, margDst_add, margDst_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin]; exact hM h₁.2 h₂.2 ha hb hab

/-- `PiCouplings μ ν` is contained in `PiDiv {μ - ν}`. -/
theorem piCouplings_subset_piDiv_singleton [Fintype V] (μ ν : V → ℝ) :
    PiCouplings μ ν ⊆ PiDiv {μ - ν} := fun _ ⟨hγ, hsrc, hdst⟩ ↦ ⟨hγ, by simp [hsrc, hdst]⟩

private lemma eq_of_le_of_probDistSet [Finite V] {μ ν : V → ℝ}
    (hμ : μ ∈ ProbDistSet V) (hν : ν ∈ ProbDistSet V) (hle : ∀ x : V, μ x ≤ ν x) : μ = ν := by
  have instFin : Fintype V := Fintype.ofFinite V
  have hzero : ∑ x : V, (ν x - μ x) = 0 := by
    rw [Finset.sum_sub_distrib, (mem_probDistSet_iff_sum.1 hν).2,
      (mem_probDistSet_iff_sum.1 hμ).2, sub_self]
  have heq : ∀ x ∈ (Finset.univ : Finset V), ν x - μ x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sub_nonneg.2 (hle x)).1 hzero
  ext x; linarith [heq x (Finset.mem_univ x)]

/-- When `μ, ν ∈ ProbDistSet V` have disjoint supports, `PiCouplings μ ν = PiDiv {μ - ν}`. -/
theorem piCouplings_eq_piDiv_singleton_of_disjoint [Fintype V] {μ ν : V → ℝ}
    (hμ : μ ∈ ProbDistSet V) (hν : ν ∈ ProbDistSet V)
    (hdisj : ∀ x : V, μ x = 0 ∨ ν x = 0) :
    PiCouplings μ ν = PiDiv {μ - ν} := by
  refine subset_antisymm (piCouplings_subset_piDiv_singleton μ ν) ?_
  rintro γ ⟨hγ, heq⟩; rw [Set.mem_singleton_iff] at heq
  have hsrcP : margSrc γ ∈ ProbDistSet V := margSrc_mem_probDistSet hγ
  have hdstP : margDst γ ∈ ProbDistSet V := margDst_mem_probDistSet hγ
  have hle_src : ∀ x : V, μ x ≤ margSrc γ x := fun x ↦ by
    have hx := congrArg (fun g : V → ℝ ↦ g x) heq; simp only [Pi.sub_apply] at hx
    rcases hdisj x with h0 | h0
    · rw [h0]; exact ProbDistSet.nonneg hsrcP x
    · linarith [ProbDistSet.nonneg hdstP x]
  have hle_dst : ∀ x : V, ν x ≤ margDst γ x := fun x ↦ by
    have hx := congrArg (fun g : V → ℝ ↦ g x) heq; simp only [Pi.sub_apply] at hx
    rcases hdisj x with h0 | h0
    · linarith [ProbDistSet.nonneg hsrcP x]
    · rw [h0]; exact ProbDistSet.nonneg hdstP x
  exact ⟨hγ, (eq_of_le_of_probDistSet hμ hsrcP hle_src).symm,
    (eq_of_le_of_probDistSet hν hdstP hle_dst).symm⟩

/-- First inclusion of `lem:pi`: `⋃ f ∈ M, PiCouplings (f⁺) (f⁻) ⊆ PiDiv M`. -/
theorem iUnion_piCouplings_posPart_negPart_subset [Fintype V] (M : Set (V → ℝ)) :
    (⋃ f ∈ M, PiCouplings (f⁺) (f⁻)) ⊆ PiDiv M := by
  intro γ hγ; simp only [Set.mem_iUnion, mem_piCouplings_iff, exists_prop] at hγ
  rcases hγ with ⟨f, hfM, hγP, hsrc, hdst⟩
  refine ⟨hγP, ?_⟩; rw [hsrc, hdst, posPart_sub_negPart]; exact hfM

/-- Sharp equivalence for equality in `lem:pi`:
`⋃ f ∈ M, PiCouplings (f⁺) (f⁻) = PiDiv M` holds if and only if every `f ∈ M` realized as
`margSrc γ - margDst γ` for some `γ ∈ ProbDistSet (V × V)` satisfies `f⁺, f⁻ ∈ ProbDistSet V`. -/
theorem iUnion_piCouplings_posPart_negPart_eq_iff [Fintype V] (M : Set (V → ℝ)) :
    (⋃ f ∈ M, PiCouplings (f⁺) (f⁻)) = PiDiv M ↔
      ∀ f ∈ M, (∃ γ ∈ ProbDistSet (V × V), margSrc γ - margDst γ = f) →
        f⁺ ∈ ProbDistSet V ∧ f⁻ ∈ ProbDistSet V := by
  constructor
  · intro heq f hfM ⟨γ, hγP, hdiff⟩
    have hmem : γ ∈ ⋃ g ∈ M, PiCouplings (g⁺) (g⁻) := by rw [heq]; exact ⟨hγP, hdiff.symm ▸ hfM⟩
    simp only [Set.mem_iUnion, mem_piCouplings_iff, exists_prop] at hmem
    rcases hmem with ⟨g, _, _, hsrc, hdst⟩
    have hfg : f = g := by rw [← hdiff, hsrc, hdst, posPart_sub_negPart]
    rw [hfg, ← hsrc, ← hdst]; exact ⟨margSrc_mem_probDistSet hγP, margDst_mem_probDistSet hγP⟩
  · intro hreal; refine subset_antisymm (iUnion_piCouplings_posPart_negPart_subset M) ?_
    rintro γ ⟨hγP, hfM⟩; set f : V → ℝ := margSrc γ - margDst γ
    obtain ⟨hfpos, hfneg⟩ := hreal f hfM ⟨γ, hγP, rfl⟩
    have hsrcP : margSrc γ ∈ ProbDistSet V := margSrc_mem_probDistSet hγP
    have hdstP : margDst γ ∈ ProbDistSet V := margDst_mem_probDistSet hγP
    have hle_pos : ∀ x : V, (f⁺) x ≤ margSrc γ x := fun x ↦ by
      rw [Pi.posPart_apply, posPart_def]; refine sup_le ?_ (ProbDistSet.nonneg hsrcP x)
      have hsub : f x = margSrc γ x - margDst γ x := rfl
      linarith [ProbDistSet.nonneg hdstP x]
    have hle_neg : ∀ x : V, (f⁻) x ≤ margDst γ x := fun x ↦ by
      rw [Pi.negPart_apply, negPart_def]; refine sup_le ?_ (ProbDistSet.nonneg hdstP x)
      have hsub : f x = margSrc γ x - margDst γ x := rfl
      linarith [ProbDistSet.nonneg hsrcP x]
    exact Set.mem_iUnion₂.2 ⟨f, hfM, hγP,
      (eq_of_le_of_probDistSet hfpos hsrcP hle_pos).symm,
      (eq_of_le_of_probDistSet hfneg hdstP hle_neg).symm⟩

/-- Sufficient condition for equality in `lem:pi`: if `M ⊆ {f | f⁺ ∈ ProbDistSet V ∧
f⁻ ∈ ProbDistSet V}`, then `⋃ f ∈ M, PiCouplings (f⁺) (f⁻) = PiDiv M`. -/
theorem iUnion_piCouplings_posPart_negPart_eq_of_subset [Fintype V] {M : Set (V → ℝ)}
    (hM : M ⊆ {f : V → ℝ | f⁺ ∈ ProbDistSet V ∧ f⁻ ∈ ProbDistSet V}) :
    (⋃ f ∈ M, PiCouplings (f⁺) (f⁻)) = PiDiv M :=
  (iUnion_piCouplings_posPart_negPart_eq_iff M).2 fun _ hf _ ↦ hM hf

/-- Counterexample showing the literal necessity direction of `lem:pi` fails when `M` contains
elements outside the range of `γ ↦ margSrc γ - margDst γ` on `ProbDistSet (V × V)`:
on `Fin 2`, `M = {fun x ↦ if x = 0 then 2 else -2}` satisfies equality (`∅ = ∅`) despite
`(f⁺) 0 = 2 ∉ [0, 1]`. -/
theorem lem_pi_literal_counterexample :
    ∃ (V : Type) (_ : Fintype V) (M : Set (V → ℝ)),
      (⋃ f ∈ M, PiCouplings (f⁺) (f⁻)) = PiDiv M ∧
        ¬ M ⊆ {f : V → ℝ | f⁺ ∈ ProbDistSet V ∧ f⁻ ∈ ProbDistSet V} := by
  let f₀ : Fin 2 → ℝ := fun x ↦ if x = 0 then 2 else -2
  refine ⟨Fin 2, inferInstance, {f₀}, ?_, ?_⟩
  · rw [iUnion_piCouplings_posPart_negPart_eq_iff]
    rintro f rfl ⟨γ, hγP, heq⟩
    have h0 : margSrc γ 0 - margDst γ 0 = 2 := by
      simpa [f₀] using congrArg (fun g : Fin 2 → ℝ ↦ g 0) heq
    have hle1 : margSrc γ 0 ≤ 1 := ProbDistSet.le_one (margSrc_mem_probDistSet hγP) 0
    have hge0 : 0 ≤ margDst γ 0 := ProbDistSet.nonneg (margDst_mem_probDistSet hγP) 0
    linarith
  · intro hsub
    have hle1 : (f₀⁺) 0 ≤ 1 := ProbDistSet.le_one (hsub (Set.mem_singleton f₀)).1 0
    have hval : (f₀⁺) 0 = 2 := by rw [Pi.posPart_apply, posPart_eq_self.2] <;> simp [f₀]
    linarith

end BeckmannAndPiDiv

/-! ### 2. Divergence–Marginal Identity and Infimal Comparison (Section 3.1) -/

section DivergenceMarginalIdentity
variable {V : Type*} {G : Digraph V}

/-- Divergence–marginal identity (`lem:pitodiv`): for any path profile `q ∈ ProbDistSet (Walk G)`
with `HasFiniteFlow q`, `divFlow (edgeFlow q) = margSrc (transportPlan q) - margDst
(transportPlan q)`. -/
theorem divFlow_edgeFlow [Fintype V] {q : Walk G → ℝ} (hq : q ∈ ProbDistSet (Walk G))
    (hfin : HasFiniteFlow q) :
    divFlow (edgeFlow q) = margSrc (transportPlan q) - margDst (transportPlan q) := by
  classical
  have hconn := (connectsDist_iff_tsum q (margSrc (transportPlan q))
    (margDst (transportPlan q))).1 ⟨hq, rfl, rfl⟩
  ext x; rw [divFlow_def, Pi.sub_apply]
  let term : Edge G → Walk G → ℝ := fun e w ↦
    ((if e.src = x then (w.edgeCount e : ℝ) else 0) -
      (if e.dst = x then (w.edgeCount e : ℝ) else 0)) * q w
  have hs_src : ∀ e : Edge G,
      Summable fun w : Walk G ↦ (if e.src = x then (w.edgeCount e : ℝ) else 0) * q w := fun e ↦ by
    by_cases h : e.src = x <;> [simpa [h] using hfin e; simp [h, summable_zero]]
  have hs_dst : ∀ e : Edge G,
      Summable fun w : Walk G ↦ (if e.dst = x then (w.edgeCount e : ℝ) else 0) * q w := fun e ↦ by
    by_cases h : e.dst = x <;> [simpa [h] using hfin e; simp [h, summable_zero]]
  have hs_term : ∀ e : Edge G, Summable (term e) := fun e ↦ by
    simpa [term, sub_mul] using (hs_src e).sub (hs_dst e)
  have hLHS :
      (∑ e : Edge G, if e.src = x then edgeFlow q e else 0) -
        (∑ e : Edge G, if e.dst = x then edgeFlow q e else 0) =
      ∑ e : Edge G, ∑' w : Walk G, term e w := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h1 : (if e.src = x then edgeFlow q e else 0) =
        ∑' w : Walk G, (if e.src = x then (w.edgeCount e : ℝ) else 0) * q w := by
      by_cases h : e.src = x <;> simp [h, edgeFlow_def]
    have h2 : (if e.dst = x then edgeFlow q e else 0) =
        ∑' w : Walk G, (if e.dst = x then (w.edgeCount e : ℝ) else 0) * q w := by
      by_cases h : e.dst = x <;> simp [h, edgeFlow_def]
    rw [h1, h2, ← (hs_src e).tsum_sub (hs_dst e)]
    exact tsum_congr fun w ↦ by simp only [term, sub_mul]
  have hwalk : ∀ w : Walk G, (∑ e : Edge G, term e w) =
      (if w.src = x then q w else 0) - (if w.dst = x then q w else 0) := fun w ↦ by
    have hsum : (∑ e : Edge G, term e w) = divFlow (fun e ↦ (w.edgeCount e : ℝ)) x * q w := by
      rw [divFlow_def, sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_; dsimp only [term]
      by_cases hs : e.src = x <;> by_cases hd : e.dst = x <;> simp [hs, hd]
    rw [hsum, divFlow_edgeCount]
    by_cases hs : w.src = x <;> by_cases hd : w.dst = x <;> simp [hs, hd]
  have hs_ind : ∀ P : Walk G → Prop, Summable fun w : Walk G ↦ if P w then q w else 0 := fun _ ↦
    (ProbDistSet.summable hq).of_nonneg_of_le (fun w ↦ by split_ifs; exacts [hq.1 w, le_rfl])
      (fun w ↦ by split_ifs; exacts [le_rfl, hq.1 w])
  have hsrc_eq : (∑' w : Walk G, if w.src = x then q w else 0) = margSrc (transportPlan q) x :=
    (tsum_congr fun w ↦ by by_cases hw : w.src = x <;> simp [hw]).trans
      ((tsum_subtype {w : Walk G | w.src = x} q).symm.trans (hconn.2.1 x))
  have hdst_eq : (∑' w : Walk G, if w.dst = x then q w else 0) = margDst (transportPlan q) x :=
    (tsum_congr fun w ↦ by by_cases hw : w.dst = x <;> simp [hw]).trans
      ((tsum_subtype {w : Walk G | w.dst = x} q).symm.trans (hconn.2.2 x))
  rw [hLHS, (Summable.tsum_finsetSum fun e _ ↦ hs_term e).symm, tsum_congr hwalk,
    (hs_ind _).tsum_sub (hs_ind _), hsrc_eq, hdst_eq]

/-- A profile `q ∈ ProbDistSet (Walk G)` with `HasFiniteFlow q` belongs to
`FeasibleProfiles G (PiDiv M)` if and only if `divFlow (edgeFlow q) ∈ M`. -/
theorem mem_feasibleProfiles_piDiv_iff [Fintype V] {M : Set (V → ℝ)} {q : Walk G → ℝ}
    (hq : q ∈ ProbDistSet (Walk G)) (hfin : HasFiniteFlow q) :
    q ∈ FeasibleProfiles G (PiDiv M) ↔ divFlow (edgeFlow q) ∈ M := by
  rw [mem_feasibleProfiles_iff, mem_piDiv_iff, and_iff_right hq,
    and_iff_right (transportPlan_mem_probDistSet hq), divFlow_edgeFlow hq hfin]

/-- Infimal comparison (`eq:min`): the infimum of `H` over Beckmann-feasible flows is at most the
infimum of `H (edgeFlow q)` over finite-flow feasible profiles in `PiDiv M`. -/
theorem sInf_beckmann_le_sInf_profile [Fintype V] {M : Set (V → ℝ)} {H : (Edge G → ℝ) → ℝ}
    (hne : {q ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q}.Nonempty)
    (hbdd : BddBelow (H '' {i ∈ orthant (Edge G) | divFlow i ∈ M})) :
    sInf (H '' {i ∈ orthant (Edge G) | divFlow i ∈ M}) ≤
      sInf ((fun q ↦ H (edgeFlow q)) ''
        {q ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q}) := by
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨q, ⟨hq, hfin⟩, rfl⟩
  exact csInf_le hbdd ⟨edgeFlow q, ⟨fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq.1) e,
    (mem_feasibleProfiles_piDiv_iff hq.1 hfin).1 hq⟩, rfl⟩

end DivergenceMarginalIdentity

/-! ### 3. The Smirnov Decomposition (Section 3.2) -/

section SmirnovDecomposition
variable {V : Type*}

private lemma divFlow_basisVec [Fintype V] {G : Digraph V} (e₀ : Edge G) (z : V) :
    divFlow (basisVec e₀) z =
      by classical exact (if e₀.src = z then (1 : ℝ) else 0) - (if e₀.dst = z then 1 else 0) := by
  classical
  have h : basisVec e₀ = fun e : Edge G ↦ ((Walk.single e₀).edgeCount e : ℝ) := by
    ext e; simp [Walk.edgeCount_single, basisVec_def, Pi.single_apply, eq_comm]
  rw [h, divFlow_edgeCount]; simp only [Walk.src_single, Walk.dst_single]
  by_cases hs : e₀.src = z <;> by_cases hd : e₀.dst = z <;> simp [hs, hd]

private lemma exists_out_edge_of_divFlow_pos [Fintype V] {G : Digraph V} {i : Edge G → ℝ}
    (hi : ∀ e : Edge G, 0 ≤ i e) {x : V} (hx : 0 < divFlow i x) :
    ∃ e : Edge G, e.src = x ∧ e.dst ≠ x ∧ 0 < i e := by
  classical
  have hsplit : divFlow i x =
      (∑ e : Edge G, if e.src = x ∧ e.dst ≠ x then i e else 0) -
        (∑ e : Edge G, if e.dst = x ∧ e.src ≠ x then i e else 0) := by
    rw [divFlow_def, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hs : e.src = x <;> by_cases hd : e.dst = x <;> simp [hs, hd]
  have hneg_sum : 0 ≤ ∑ e : Edge G, if e.dst = x ∧ e.src ≠ x then i e else 0 :=
    Finset.sum_nonneg fun e _ ↦ by split_ifs; exacts [hi e, le_rfl]
  have hpos_sum : (∑ e : Edge G, (0 : ℝ)) <
      ∑ e : Edge G, if e.src = x ∧ e.dst ≠ x then i e else 0 := by
    rw [Finset.sum_const_zero]; linarith
  obtain ⟨e, _, he⟩ := Finset.exists_lt_of_sum_lt hpos_sum
  split_ifs at he with hcond
  · exact ⟨e, hcond.1, hcond.2, he⟩
  · exact absurd he (lt_irrefl 0)

/-- Positive-flow path extraction (`lem:aux`): given `i ≥ 0` and `x` with `0 < divFlow i x`, there
exists a walk `w` starting at `x`, ending at a node with `divFlow i w.dst < 0`, and using only
edges with `0 < i e`. -/
theorem exists_pos_walk_of_divFlow_pos [Fintype V] {G : Digraph V} {i : Edge G → ℝ}
    (hi : ∀ e : Edge G, 0 ≤ i e) {x : V} (hx : 0 < divFlow i x) :
    ∃ w : Walk G, w.src = x ∧ divFlow i w.dst < 0 ∧ ∀ e : Edge G, w.memEdge e → 0 < i e := by
  classical
  let posEdges : (Edge G → ℝ) → Finset (Edge G) := fun j ↦
    Finset.univ.filter fun e : Edge G ↦ 0 < j e
  suffices hgen : ∀ k : ℕ, ∀ j : Edge G → ℝ, (∀ e, 0 ≤ j e) → (posEdges j).card = k →
      ∀ x₀ : V, 0 < divFlow j x₀ →
      ∃ w : Walk G, w.src = x₀ ∧ divFlow j w.dst < 0 ∧ ∀ e : Edge G, w.memEdge e → 0 < j e from
    hgen (posEdges i).card i hi rfl x hx
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j hj hcard x₀ hx₀
    obtain ⟨e₀, he₀s, he₀d, he₀pos⟩ := exists_out_edge_of_divFlow_pos hj hx₀
    let y : V := e₀.dst
    have hxy : x₀ ≠ y := he₀d.symm
    by_cases hy : divFlow j y < 0
    · exact ⟨Walk.single e₀, he₀s, hy, fun e he ↦ by
        rw [Walk.memEdge_single] at he; exact he ▸ he₀pos⟩
    · have hy_nonneg : 0 ≤ divFlow j y := not_lt.1 hy
      let j₁ : Edge G → ℝ := j - j e₀ • basisVec e₀
      have hj₁_nonneg : ∀ e : Edge G, 0 ≤ j₁ e := fun e ↦ by
        dsimp only [j₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases he : e = e₀
        · subst he; simp [basisVec_apply_self]
        · rw [basisVec_apply_of_ne he, mul_zero, sub_zero]; exact hj e
      have hj₁_supp : posEdges j₁ = (posEdges j).erase e₀ := by
        ext e; simp only [posEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          j₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        by_cases he : e = e₀
        · subst he; simp [basisVec_apply_self]
        · rw [basisVec_apply_of_ne he, mul_zero, sub_zero]
          exact ⟨fun h ↦ ⟨he, h⟩, fun ⟨_, h⟩ ↦ h⟩
      have he₀_mem : e₀ ∈ posEdges j := Finset.mem_filter.2 ⟨Finset.mem_univ _, he₀pos⟩
      have hk1 : (posEdges j₁).card < k := by
        rw [← hcard, hj₁_supp]; exact Finset.card_lt_card (Finset.erase_ssubset he₀_mem)
      have hj₁_div : ∀ z : V, divFlow j₁ z =
          divFlow j z - j e₀ * ((if x₀ = z then 1 else 0) - (if y = z then 1 else 0)) := fun z ↦ by
        rw [show j₁ = j - j e₀ • basisVec e₀ from rfl, divFlow_sub, divFlow_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, divFlow_basisVec, he₀s]
      have hj₁_y : 0 < divFlow j₁ y := by
        rw [hj₁_div y]; simp only [y, hxy, ↓reduceIte, zero_sub, mul_neg, mul_one, sub_neg_eq_add]
        linarith
      obtain ⟨w₀, hw₀s, hw₀d, hw₀mem⟩ := ih (posEdges j₁).card hk1 j₁ hj₁_nonneg rfl y hj₁_y
      have hw₀_ne_y : w₀.dst ≠ y := fun h ↦ by linarith [h ▸ hw₀d]
      have hw₀_mem_j : ∀ e : Edge G, w₀.memEdge e → 0 < j e := fun e he ↦ by
        have hpos := hw₀mem e he
        by_cases hee₀ : e = e₀
        · subst hee₀; simp [j₁, basisVec_apply_self] at hpos
        · simpa [j₁, basisVec_apply_of_ne hee₀] using hpos
      by_cases hloop : w₀.dst = x₀
      · let wL : Walk G := (Walk.single e₀).comp w₀ (by simpa [Walk.dst_single] using hw₀s.symm)
        let S : Finset (Edge G) := Finset.univ.filter fun e : Edge G ↦ wL.memEdge e
        have he₀S : e₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Walk.memEdge_comp _ _ _ _).2 (Or.inl ((Walk.memEdge_single _ _).2 rfl))⟩
        have hS_ne : S.Nonempty := ⟨e₀, he₀S⟩
        have hS_pos : ∀ e ∈ S, 0 < j e ∧ 0 < wL.edgeCount e := fun e he ↦ by
          have hmem : wL.memEdge e := (Finset.mem_filter.1 he).2
          have hcnt : 0 < wL.edgeCount e := (Walk.edgeCount_pos_iff_memEdge e wL).2 hmem
          rcases (Walk.memEdge_comp _ _ _ _).1 hmem with h1 | h2
          · rw [Walk.memEdge_single] at h1; exact ⟨h1 ▸ he₀pos, hcnt⟩
          · exact ⟨hw₀_mem_j e h2, hcnt⟩
        let ratio : Edge G → ℝ := fun e ↦ j e / (wL.edgeCount e : ℝ)
        let m : ℝ := S.inf' hS_ne ratio
        obtain ⟨eStar, heStar_mem, heStar_eq⟩ := Finset.exists_mem_eq_inf' hS_ne ratio
        have hm_pos : 0 < m := (Finset.lt_inf'_iff hS_ne).2 fun e he ↦
          div_pos (hS_pos e he).1 (Nat.cast_pos.2 (hS_pos e he).2)
        let j' : Edge G → ℝ := j - m • fun e : Edge G ↦ (wL.edgeCount e : ℝ)
        have hj'_nonneg : ∀ e : Edge G, 0 ≤ j' e := fun e ↦ by
          dsimp only [j', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases he : wL.memEdge e
          · have heS : e ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
            have hmul : m * (wL.edgeCount e : ℝ) ≤ j e :=
              (le_div_iff₀ (Nat.cast_pos.2 (hS_pos e heS).2)).1 (Finset.inf'_le ratio heS)
            linarith
          · have hcnt0 : wL.edgeCount e = 0 := by
              by_contra hne
              exact he ((Walk.edgeCount_pos_iff_memEdge e wL).1 (Nat.pos_of_ne_zero hne))
            simp [hcnt0, hj e]
        have hj'_eStar : j' eStar = 0 := by
          dsimp only [j', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, m]
          rw [heStar_eq]; dsimp only [ratio]
          rw [div_mul_cancel₀ _ (Nat.cast_pos.2 (hS_pos eStar heStar_mem).2).ne', sub_self]
        have hj'_le : ∀ e : Edge G, j' e ≤ j e := fun e ↦ by
          dsimp only [j', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linarith [mul_nonneg hm_pos.le (Nat.cast_nonneg (wL.edgeCount e) : (0 : ℝ) ≤ _)]
        have hj'_supp : posEdges j' ⊂ posEdges j := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun e he ↦ Finset.mem_filter.2
            ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.1 he).2 (hj'_le e)⟩, fun heq ↦ ?_⟩
          have heS : eStar ∈ posEdges j :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (hS_pos eStar heStar_mem).1⟩
          rw [← heq] at heS; linarith [(Finset.mem_filter.1 heS).2, hj'_eStar]
        have hj'_div : divFlow j' = divFlow j := by
          ext z; rw [show j' = j - m • fun e : Edge G ↦ (wL.edgeCount e : ℝ) from rfl,
            divFlow_sub, divFlow_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, divFlow_edgeCount,
            show wL.src = x₀ from he₀s, show wL.dst = x₀ from hloop, sub_self, mul_zero, sub_zero]
        obtain ⟨w, hws, hwd, hwmem⟩ := ih (posEdges j').card
          (hcard ▸ Finset.card_lt_card hj'_supp) j' hj'_nonneg rfl x₀ (by rwa [hj'_div])
        exact ⟨w, hws, hj'_div ▸ hwd, fun e he ↦ lt_of_lt_of_le (hwmem e he) (hj'_le e)⟩
      · let w : Walk G := (Walk.single e₀).comp w₀ (by simpa [Walk.dst_single] using hw₀s.symm)
        have hwd : divFlow j w.dst < 0 := by
          change divFlow j w₀.dst < 0
          have hdiv := hj₁_div w₀.dst
          simp only [Ne.symm hloop, hw₀_ne_y.symm, ↓reduceIte, sub_self, mul_zero, sub_zero]
            at hdiv
          linarith
        refine ⟨w, he₀s, hwd, fun e he ↦ ?_⟩
        rcases (Walk.memEdge_comp _ _ _ _).1 he with h1 | h2
        · rw [Walk.memEdge_single] at h1; exact h1 ▸ he₀pos
        · exact hw₀_mem_j e h2

private def revDigraph (G : Digraph V) : Digraph V where
  Adj x y := G.Adj y x

private def revEdgeEquiv (G : Digraph V) : Edge (revDigraph G) ≃ Edge G where
  toFun e := Edge.mk' e.adj
  invFun e := Edge.mk' (G := revDigraph G) e.adj
  left_inv _ := Edge.ext rfl rfl
  right_inv _ := Edge.ext rfl rfl

private def revArrowWalk {G : Digraph V} {x : V} :
    ∀ {y : V}, ArrowWalk (revDigraph G).AdjHom x y → ArrowWalk G.AdjHom y x
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil x
  | _, @Quiver.Path.cons _ .(_) _ _ _ p a =>
      ((ArrowWalk.nil _).cons ⟨a.down⟩).comp (revArrowWalk p)

private lemma mem_arrows_revArrowWalk {G : Digraph V} {x y : V}
    (p : ArrowWalk (revDigraph G).AdjHom x y)
    {b : Σ u v : V, G.AdjHom u v} (hb : b ∈ (revArrowWalk p).arrows) :
    (⟨b.2.1, b.1, ⟨b.2.2.down⟩⟩ : Σ u v : V, (revDigraph G).AdjHom u v) ∈ p.arrows := by
  induction p with
  | nil => simp [revArrowWalk] at hb
  | cons p a ih =>
    simp only [revArrowWalk, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
      List.nil_append, List.mem_append, List.mem_singleton] at hb ⊢
    rcases hb with rfl | hb'
    · exact Or.inr rfl
    · exact Or.inl (ih hb')

private def revWalk {G : Digraph V} (w : Walk (revDigraph G)) : Walk G :=
  ⟨w.dst, w.src, revArrowWalk w.walk⟩

private lemma revWalk_src {G : Digraph V} (w : Walk (revDigraph G)) : (revWalk w).src = w.dst := rfl
private lemma revWalk_dst {G : Digraph V} (w : Walk (revDigraph G)) : (revWalk w).dst = w.src := rfl

private lemma revWalk_memEdge {G : Digraph V} {w : Walk (revDigraph G)} {e : Edge G}
    (he : (revWalk w).memEdge e) : w.memEdge ((revEdgeEquiv G).symm e) := by
  rw [Walk.memEdge_def, Walk.edgeList_def] at he ⊢; rw [List.mem_map] at he ⊢
  obtain ⟨b, hb, hbe⟩ := he
  refine ⟨⟨b.2.1, b.1, ⟨b.2.2.down⟩⟩, mem_arrows_revArrowWalk w.walk hb, ?_⟩
  have h1 := (revDigraph G).sigmaAdjHomEquiv_apply_coe ⟨b.2.1, b.1, ⟨b.2.2.down⟩⟩
  have h2 := G.sigmaAdjHomEquiv_apply_coe b
  have hbe_coe : ((G.sigmaAdjHomEquiv b : Edge G) : V × V) = (e : V × V) := congrArg Subtype.val hbe
  rw [h2] at hbe_coe
  exact Edge.ext ((congrArg Prod.fst h1).trans (congrArg Prod.snd hbe_coe))
    ((congrArg Prod.snd h1).trans (congrArg Prod.fst hbe_coe))

private lemma divFlow_revDigraph [Fintype V] {G : Digraph V} (i : Edge G → ℝ) (z : V) :
    divFlow (G := revDigraph G) (fun e ↦ i (revEdgeEquiv G e)) z = - divFlow i z := by
  classical
  have h1 : (∑ e : Edge (revDigraph G), if e.src = z then i (revEdgeEquiv G e) else 0) =
      ∑ e : Edge G, if e.dst = z then i e else 0 :=
    Fintype.sum_equiv (revEdgeEquiv G) _ _ fun _ ↦ rfl
  have h2 : (∑ e : Edge (revDigraph G), if e.dst = z then i (revEdgeEquiv G e) else 0) =
      ∑ e : Edge G, if e.src = z then i e else 0 :=
    Fintype.sum_equiv (revEdgeEquiv G) _ _ fun _ ↦ rfl
  rw [divFlow_def, divFlow_def, h1, h2]; ring

/-- Backward positive-flow path extraction (Remark after `lem:aux`): given `i ≥ 0` and `y` with
`divFlow i y < 0`, there exists a walk `w` starting at a node with `0 < divFlow i w.src`, ending
at `y`, and using only edges with `0 < i e`. -/
theorem exists_pos_walk_of_divFlow_neg [Fintype V] {G : Digraph V} {i : Edge G → ℝ}
    (hi : ∀ e : Edge G, 0 ≤ i e) {y : V} (hy : divFlow i y < 0) :
    ∃ w : Walk G, 0 < divFlow i w.src ∧ w.dst = y ∧ ∀ e : Edge G, w.memEdge e → 0 < i e := by
  obtain ⟨w, hws, hwd, hwmem⟩ := exists_pos_walk_of_divFlow_pos
    (G := revDigraph G) (i := fun e ↦ i (revEdgeEquiv G e)) (fun e ↦ hi _)
    (by rw [divFlow_revDigraph]; linarith)
  refine ⟨revWalk w, ?_, ?_, fun e he ↦ hwmem _ (revWalk_memEdge he)⟩
  · rw [revWalk_src]; rw [divFlow_revDigraph] at hwd; linarith
  · rw [revWalk_dst, hws]

private lemma margSrc_basisVec_prod [Fintype V] (x₀ y₀ : V) :
    margSrc (basisVec (x₀, y₀)) = basisVec x₀ := by
  classical
  ext x; rw [margSrc_def]
  by_cases hx : x = x₀
  · subst hx
    rw [basisVec_apply_self, Finset.sum_eq_single y₀
      (fun y _ hy ↦ basisVec_apply_of_ne fun h ↦ hy (congrArg Prod.snd h))
      (fun h ↦ absurd (Finset.mem_univ y₀) h), basisVec_apply_self]
  · rw [basisVec_apply_of_ne hx]
    exact Finset.sum_eq_zero fun y _ ↦ basisVec_apply_of_ne fun h ↦ hx (congrArg Prod.fst h)

private lemma margDst_basisVec_prod [Fintype V] (x₀ y₀ : V) :
    margDst (basisVec (x₀, y₀)) = basisVec y₀ := by
  classical
  ext y; rw [margDst_def]
  by_cases hy : y = y₀
  · subst hy
    rw [basisVec_apply_self, Finset.sum_eq_single x₀
      (fun x _ hx ↦ basisVec_apply_of_ne fun h ↦ hx (congrArg Prod.fst h))
      (fun h ↦ absurd (Finset.mem_univ x₀) h), basisVec_apply_self]
  · rw [basisVec_apply_of_ne hy]
    exact Finset.sum_eq_zero fun x _ ↦ basisVec_apply_of_ne fun h ↦ hy (congrArg Prod.snd h)

private lemma exists_pos_of_mem_probDistSet [Finite V] {μ : V → ℝ}
    (hμ : μ ∈ ProbDistSet V) : ∃ x : V, 0 < μ x := by
  have := Fintype.ofFinite V
  by_contra hnot
  have h0 : ∑ x : V, μ x = 0 := Finset.sum_eq_zero fun x _ ↦
    le_antisymm (not_lt.1 fun hlt ↦ hnot ⟨x, hlt⟩) (ProbDistSet.nonneg hμ x)
  linarith [(mem_probDistSet_iff_sum.1 hμ).2]

private lemma eq_basisVec_of_one_le_on_posSupport [Finite V] {μ : V → ℝ}
    (hμ : μ ∈ ProbDistSet V)
    (hle1 : ∀ x : V, 0 < μ x → 1 ≤ μ x) :
    ∃ x₀ : V, (∀ x : V, 0 < μ x ↔ x = x₀) ∧ μ = basisVec x₀ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x₀, hx₀p⟩ := exists_pos_of_mem_probDistSet hμ
  have huniq : ∀ x : V, 0 < μ x ↔ x = x₀ := fun x ↦ ⟨fun hxp ↦ by
    by_contra hne_x
    have h1 := hle1 x hxp; have h2 := hle1 x₀ hx₀p
    have hle_sum : μ x + μ x₀ ≤ ∑ v : V, μ v := by
      rw [← Finset.sum_pair hne_x]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun v _ _ ↦ ProbDistSet.nonneg hμ v
    linarith [(mem_probDistSet_iff_sum.1 hμ).2], fun heq ↦ heq ▸ hx₀p⟩
  refine ⟨x₀, huniq, ?_⟩
  ext x
  by_cases hx : x = x₀
  · subst hx; rw [basisVec_apply_self]; exact le_antisymm (ProbDistSet.le_one hμ x) (hle1 x hx₀p)
  · have hle0 : μ x ≤ 0 := not_lt.1 fun hlt ↦ hx ((huniq x).1 hlt)
    rw [basisVec_apply_of_ne hx]; exact le_antisymm hle0 (ProbDistSet.nonneg hμ x)

private lemma posPart_negPart_step [Fintype V] {G : Digraph V} {j : Edge G → ℝ} {m : ℝ}
    (hm_lt : m < 1) {sw₀ : SimpleWalk G}
    (hx₀ : 0 < divFlow j sw₀.1.src) (hy₀ : divFlow j sw₀.1.dst < 0)
    (hm_x₀ : m ≤ (divFlow j)⁺ sw₀.1.src) (hm_y₀ : m ≤ (divFlow j)⁻ sw₀.1.dst) :
    let j' : Edge G → ℝ := (1 - m)⁻¹ • (j - m • fun e ↦ (sw₀.1.edgeCount e : ℝ))
    (divFlow j')⁺ = (1 - m)⁻¹ • ((divFlow j)⁺ - m • basisVec sw₀.1.src) ∧
      (divFlow j')⁻ = (1 - m)⁻¹ • ((divFlow j)⁻ - m • basisVec sw₀.1.dst) := by
  classical
  intro j'
  have h1m_pos : 0 < (1 - m)⁻¹ := inv_pos.2 (sub_pos.2 hm_lt)
  have hne : sw₀.1.src ≠ sw₀.1.dst := fun h ↦ by linarith [h ▸ hx₀]
  have hdiv : ∀ z : V, divFlow j' z = (1 - m)⁻¹ *
      (divFlow j z - m * ((if sw₀.1.src = z then 1 else 0) -
        (if sw₀.1.dst = z then 1 else 0))) := fun z ↦ by
    dsimp only [j']
    rw [divFlow_smul, divFlow_sub, divFlow_smul, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, divFlow_edgeCount]
  have hdiv_src : divFlow j' sw₀.1.src = (1 - m)⁻¹ * (divFlow j sw₀.1.src - m) := by
    rw [hdiv]; simp [hne.symm]
  have hdiv_dst : divFlow j' sw₀.1.dst = (1 - m)⁻¹ * (divFlow j sw₀.1.dst + m) := by
    rw [hdiv]; simp [hne]
  have hm_x₀' : m ≤ divFlow j sw₀.1.src := by
    simpa [Pi.posPart_apply, posPart_eq_self.2 hx₀.le] using hm_x₀
  have hm_y₀' : m ≤ -divFlow j sw₀.1.dst := by
    simpa [Pi.negPart_apply, negPart_eq_neg.2 hy₀.le] using hm_y₀
  have hge0_src : 0 ≤ (1 - m)⁻¹ * (divFlow j sw₀.1.src - m) :=
    mul_nonneg h1m_pos.le (by linarith)
  have hle0_dst : (1 - m)⁻¹ * (divFlow j sw₀.1.dst + m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1m_pos.le (by linarith)
  constructor
  · ext z
    rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.posPart_apply, Pi.posPart_apply,
      smul_eq_mul, smul_eq_mul]
    by_cases hzx : z = sw₀.1.src
    · rw [hzx, hdiv_src, posPart_eq_self.2 hge0_src, posPart_eq_self.2 hx₀.le,
        basisVec_apply_self, mul_one]
    · by_cases hzy : z = sw₀.1.dst
      · rw [hzy, hdiv_dst, posPart_eq_zero.2 hle0_dst, posPart_eq_zero.2 hy₀.le,
          basisVec_apply_of_ne hne.symm, mul_zero, sub_zero, mul_zero]
      · have hdivz : divFlow j' z = (1 - m)⁻¹ * divFlow j z := by
          rw [hdiv z]; simp [Ne.symm hzx, Ne.symm hzy]
        rw [hdivz, basisVec_apply_of_ne hzx, mul_zero, sub_zero]
        by_cases hz : 0 ≤ divFlow j z
        · rw [posPart_eq_self.2 (mul_nonneg h1m_pos.le hz), posPart_eq_self.2 hz]
        · have hz' := (not_le.1 hz).le
          rw [posPart_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos h1m_pos.le hz'),
            posPart_eq_zero.2 hz', mul_zero]
  · ext z
    rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, Pi.negPart_apply, Pi.negPart_apply,
      smul_eq_mul, smul_eq_mul]
    by_cases hzy : z = sw₀.1.dst
    · rw [hzy, hdiv_dst, negPart_eq_neg.2 hle0_dst, negPart_eq_neg.2 hy₀.le,
        basisVec_apply_self, mul_one]; ring
    · by_cases hzx : z = sw₀.1.src
      · rw [hzx, hdiv_src, negPart_eq_zero.2 hge0_src, negPart_eq_zero.2 hx₀.le,
          basisVec_apply_of_ne hne, mul_zero, sub_zero, mul_zero]
      · have hdivz : divFlow j' z = (1 - m)⁻¹ * divFlow j z := by
          rw [hdiv z]; simp [Ne.symm hzx, Ne.symm hzy]
        rw [hdivz, basisVec_apply_of_ne hzy, mul_zero, sub_zero]
        by_cases hz : divFlow j z ≤ 0
        · rw [negPart_eq_neg.2 (mul_nonpos_of_nonneg_of_nonpos h1m_pos.le hz),
            negPart_eq_neg.2 hz, mul_neg]
        · have hz' := (not_le.1 hz).le
          rw [negPart_eq_zero.2 (mul_nonneg h1m_pos.le hz'), negPart_eq_zero.2 hz', mul_zero]

private lemma smirnov_edge_exists [Fintype V] {G : Digraph V} {j : Edge G → ℝ}
    (hj : ∀ e : Edge G, 0 ≤ j e) (hjpos : (divFlow j)⁺ ∈ ProbDistSet V) :
    ∃ e : Edge G, ∃ sw : SimpleWalk G,
      ((∀ e', sw.1.memEdge e' → 0 < j e') ∧ 0 < (divFlow j)⁺ sw.1.src ∧
        0 < (divFlow j)⁻ sw.1.dst) ∧ sw.1.memEdge e := by
  classical
  obtain ⟨x₀, hx₀p⟩ := exists_pos_of_mem_probDistSet hjpos
  rw [Pi.posPart_apply, posPart_pos_iff] at hx₀p
  obtain ⟨w, hws, hwd, hwm⟩ := exists_pos_walk_of_divFlow_pos hj hx₀p
  let sw := w.eraseLoops
  have hsw_src : sw.1.src = x₀ := by dsimp only [sw]; rw [Walk.eraseLoops_src, hws]
  have hsw_dst : divFlow j sw.1.dst < 0 := by dsimp only [sw]; rw [Walk.eraseLoops_dst]; exact hwd
  have hne : sw.1.src ≠ sw.1.dst := fun h ↦ by linarith [h ▸ hsw_src ▸ hx₀p]
  have hlen : 0 < sw.1.length := by
    by_contra h0
    exact hne (by rw [Walk.eq_nil_of_length_zero (Nat.eq_zero_of_not_pos h0),
      Walk.src_nil, Walk.dst_nil])
  have hnel : sw.1.edgeList ≠ [] := fun hn ↦ by
    have hl : sw.1.edgeList.length = 0 := by rw [hn, List.length_nil]
    rw [Walk.length_edgeList] at hl; omega
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hnel
  exact ⟨e, sw, ⟨fun e' he' ↦ hwm e' (Walk.eraseLoops_memEdge he'),
    by rw [hsw_src, Pi.posPart_apply, posPart_pos_iff]; exact hx₀p,
    by rw [Pi.negPart_apply, negPart_pos_iff]; exact hsw_dst⟩, he⟩

private lemma smirnov_base_of_eq_one [Fintype V] {G : Digraph V} {j : Edge G → ℝ}
    (hj : ∀ e : Edge G, 0 ≤ j e) (hjpos : (divFlow j)⁺ ∈ ProbDistSet V)
    (hjneg : (divFlow j)⁻ ∈ ProbDistSet V)
    (h1E : ∀ e : Edge G, (∃ sw : SimpleWalk G, (∀ e', sw.1.memEdge e' → 0 < j e') ∧
      0 < (divFlow j)⁺ sw.1.src ∧ 0 < (divFlow j)⁻ sw.1.dst ∧ sw.1.memEdge e) → 1 ≤ j e)
    (hp1 : ∀ x : V, 0 < (divFlow j)⁺ x → 1 ≤ (divFlow j)⁺ x)
    (hn1 : ∀ y : V, 0 < (divFlow j)⁻ y → 1 ≤ (divFlow j)⁻ y) :
    ∃ q ∈ FeasibleProfiles G (PiCouplings (divFlow j)⁺ (divFlow j)⁻),
      (∀ w : Walk G, 0 < q w → w.IsSimple) ∧ HasFiniteFlow q ∧
        ∀ e : Edge G, edgeFlow q e ≤ j e := by
  classical
  obtain ⟨x₀, _, hpos_eq⟩ := eq_basisVec_of_one_le_on_posSupport hjpos hp1
  obtain ⟨y₀, hy₀_uniq, hneg_eq⟩ := eq_basisVec_of_one_le_on_posSupport hjneg hn1
  have hx₀_pos : 0 < divFlow j x₀ := by
    have h := congrArg (fun g : V → ℝ ↦ g x₀) hpos_eq
    rw [basisVec_apply_self, Pi.posPart_apply] at h; rw [← posPart_pos_iff, h]; norm_num
  obtain ⟨w, hws, hwd, hwmem⟩ := exists_pos_walk_of_divFlow_pos hj hx₀_pos
  let sw₀ := w.eraseLoops
  have hsw₀_src : sw₀.1.src = x₀ := by dsimp only [sw₀]; rw [Walk.eraseLoops_src, hws]
  have hsw₀_dst : sw₀.1.dst = y₀ := (hy₀_uniq sw₀.1.dst).1
    (by dsimp only [sw₀]; rw [Walk.eraseLoops_dst, Pi.negPart_apply, negPart_pos_iff]; exact hwd)
  refine ⟨basisVec sw₀.1, ⟨basisVec_mem_probDistSet sw₀.1, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_piCouplings_iff]
    refine ⟨transportPlan_mem_probDistSet (basisVec_mem_probDistSet sw₀.1), ?_, ?_⟩
    · rw [transportPlan_single_walk, hsw₀_src, margSrc_basisVec_prod, hpos_eq]
    · rw [transportPlan_single_walk, hsw₀_dst, margDst_basisVec_prod, hneg_eq]
  · intro w' hw'
    have heq : w' = sw₀.1 := by
      by_contra hne; rw [basisVec_apply_of_ne hne] at hw'; exact lt_irrefl 0 hw'
    exact heq ▸ sw₀.2
  · exact hasFiniteFlow_of_simple_support fun w' hw' ↦ by
      by_contra hns; exact hw' (basisVec_apply_of_ne fun h ↦ hns (h ▸ sw₀.2))
  · intro e; rw [edgeFlow_single_walk]
    by_cases he : sw₀.1.memEdge e
    · have h1e : 1 ≤ j e := h1E e ⟨sw₀, fun e' he' ↦ hwmem e' (Walk.eraseLoops_memEdge he'),
        by rw [hsw₀_src, hpos_eq, basisVec_apply_self]; norm_num,
        by rw [hsw₀_dst, hneg_eq, basisVec_apply_self]; norm_num, he⟩
      exact (show (sw₀.1.edgeCount e : ℝ) ≤ 1 from
        by exact_mod_cast Walk.edgeCount_le_one_of_isSimple sw₀.2 e).trans h1e
    · have hcnt0 : sw₀.1.edgeCount e = 0 := by
        by_contra hne
        exact he ((Walk.edgeCount_pos_iff_memEdge e sw₀.1).1 (Nat.pos_of_ne_zero hne))
      simp [hcnt0, hj e]

private noncomputable def smirnovPathSet [Fintype V] {G : Digraph V} (j : Edge G → ℝ) :
    Set (SimpleWalk G) :=
  {sw : SimpleWalk G |
    (∀ e, sw.1.memEdge e → 0 < j e) ∧ 0 < (divFlow j)⁺ sw.1.src ∧ 0 < (divFlow j)⁻ sw.1.dst}

private noncomputable def smirnovEdgeSet [Fintype V] {G : Digraph V} (j : Edge G → ℝ) :
    Finset (Edge G) := by
  classical exact Finset.univ.filter fun e : Edge G ↦ ∃ sw ∈ smirnovPathSet j, sw.1.memEdge e

private noncomputable def smirnovPosSet [Fintype V] {G : Digraph V} (j : Edge G → ℝ) :
    Finset V := by
  classical exact Finset.univ.filter fun x : V ↦ 0 < (divFlow j)⁺ x

private noncomputable def smirnovNegSet [Fintype V] {G : Digraph V} (j : Edge G → ℝ) :
    Finset V := by
  classical exact Finset.univ.filter fun y : V ↦ 0 < (divFlow j)⁻ y

private noncomputable def smirnovMeas [Fintype V] {G : Digraph V} (j : Edge G → ℝ) : ℕ :=
  (smirnovEdgeSet j).card + (smirnovPosSet j).card + (smirnovNegSet j).card

private lemma mem_smirnovEdgeSet_iff [Fintype V] {G : Digraph V} {j : Edge G → ℝ}
    {e : Edge G} : e ∈ smirnovEdgeSet j ↔ ∃ sw ∈ smirnovPathSet j, sw.1.memEdge e := by
  classical simp [smirnovEdgeSet]

private lemma mem_smirnovPosSet_iff [Fintype V] {G : Digraph V} {j : Edge G → ℝ} {x : V} :
    x ∈ smirnovPosSet j ↔ 0 < (divFlow j)⁺ x := by
  classical simp [smirnovPosSet]

private lemma mem_smirnovNegSet_iff [Fintype V] {G : Digraph V} {j : Edge G → ℝ} {y : V} :
    y ∈ smirnovNegSet j ↔ 0 < (divFlow j)⁻ y := by
  classical simp [smirnovNegSet]

private lemma smirnov_pick_walk [Fintype V] {G : Digraph V} {j : Edge G → ℝ}
    (hj : ∀ e : Edge G, 0 ≤ j e) (hEdge_ne : (smirnovEdgeSet j).Nonempty)
    (hsPos_ne : (smirnovPosSet j).Nonempty) (hsNeg_ne : (smirnovNegSet j).Nonempty) :
    let m : ℝ := min ((smirnovEdgeSet j).inf' hEdge_ne j)
      (min ((smirnovPosSet j).inf' hsPos_ne (divFlow j)⁺)
        ((smirnovNegSet j).inf' hsNeg_ne (divFlow j)⁻))
    ∃ sw₀ ∈ smirnovPathSet j,
      (∃ eStar : Edge G, sw₀.1.memEdge eStar ∧ j eStar = m) ∨
        (divFlow j)⁺ sw₀.1.src = m ∨ (divFlow j)⁻ sw₀.1.dst = m := by
  let mEdge : ℝ := (smirnovEdgeSet j).inf' hEdge_ne j
  let mPos : ℝ := (smirnovPosSet j).inf' hsPos_ne (divFlow j)⁺
  let mNeg : ℝ := (smirnovNegSet j).inf' hsNeg_ne (divFlow j)⁻
  let m : ℝ := min mEdge (min mPos mNeg)
  have hmin_cases : m = mEdge ∨ m = mPos ∨ m = mNeg := by
    dsimp only [m]
    rcases min_cases mEdge (min mPos mNeg) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · rcases min_cases mPos mNeg with ⟨h', _⟩ | ⟨h', _⟩
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  rcases hmin_cases with hm_eq | hm_eq | hm_eq
  · obtain ⟨eStar, heStar_mem, heStar_eq⟩ := Finset.exists_mem_eq_inf' hEdge_ne j
    obtain ⟨sw₀, hsw₀P, hsw₀m⟩ := mem_smirnovEdgeSet_iff.1 heStar_mem
    exact ⟨sw₀, hsw₀P, Or.inl ⟨eStar, hsw₀m, heStar_eq.symm.trans hm_eq.symm⟩⟩
  · obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hsPos_ne (divFlow j)⁺
    have hx₀_pos : 0 < divFlow j x₀ := by
      have h := mem_smirnovPosSet_iff.1 hx₀_mem; rwa [Pi.posPart_apply, posPart_pos_iff] at h
    obtain ⟨w, hws, hwd, hwmem⟩ := exists_pos_walk_of_divFlow_pos hj hx₀_pos
    let sw₀ := w.eraseLoops
    exact ⟨sw₀, ⟨fun e he ↦ hwmem e (Walk.eraseLoops_memEdge he),
      by rw [Walk.eraseLoops_src, hws, Pi.posPart_apply, posPart_pos_iff]; exact hx₀_pos,
      by rw [Walk.eraseLoops_dst, Pi.negPart_apply, negPart_pos_iff]; exact hwd⟩,
      Or.inr (Or.inl (by
        dsimp only [sw₀]; rw [Walk.eraseLoops_src, hws]; exact hx₀_eq.symm.trans hm_eq.symm))⟩
  · obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := Finset.exists_mem_eq_inf' hsNeg_ne (divFlow j)⁻
    have hy₀_neg : divFlow j y₀ < 0 := by
      have h := mem_smirnovNegSet_iff.1 hy₀_mem; rwa [Pi.negPart_apply, negPart_pos_iff] at h
    obtain ⟨w, hws, hwd, hwmem⟩ := exists_pos_walk_of_divFlow_neg hj hy₀_neg
    let sw₀ := w.eraseLoops
    exact ⟨sw₀, ⟨fun e he ↦ hwmem e (Walk.eraseLoops_memEdge he),
      by rw [Walk.eraseLoops_src, Pi.posPart_apply, posPart_pos_iff]; exact hws,
      by rw [Walk.eraseLoops_dst, hwd, Pi.negPart_apply, negPart_pos_iff]; exact hy₀_neg⟩,
      Or.inr (Or.inr (by
        dsimp only [sw₀]; rw [Walk.eraseLoops_dst, hwd]; exact hy₀_eq.symm.trans hm_eq.symm))⟩

private lemma smirnov_step_reduce [Fintype V] {G : Digraph V} {j : Edge G → ℝ}
    (hj : ∀ e : Edge G, 0 ≤ j e) (hjpos : (divFlow j)⁺ ∈ ProbDistSet V)
    (hjneg : (divFlow j)⁻ ∈ ProbDistSet V) (hEdge_ne : (smirnovEdgeSet j).Nonempty)
    (hsPos_ne : (smirnovPosSet j).Nonempty) (hsNeg_ne : (smirnovNegSet j).Nonempty)
    (hm_lt_one : min ((smirnovEdgeSet j).inf' hEdge_ne j)
      (min ((smirnovPosSet j).inf' hsPos_ne (divFlow j)⁺)
        ((smirnovNegSet j).inf' hsNeg_ne (divFlow j)⁻)) < 1) :
    let m : ℝ := min ((smirnovEdgeSet j).inf' hEdge_ne j)
      (min ((smirnovPosSet j).inf' hsPos_ne (divFlow j)⁺)
        ((smirnovNegSet j).inf' hsNeg_ne (divFlow j)⁻))
    ∃ (sw₀ : SimpleWalk G) (j' : Edge G → ℝ),
      (∀ e, 0 ≤ j' e) ∧ (divFlow j')⁺ ∈ ProbDistSet V ∧ (divFlow j')⁻ ∈ ProbDistSet V ∧
      (divFlow j')⁺ = (1 - m)⁻¹ • ((divFlow j)⁺ - m • basisVec sw₀.1.src) ∧
      (divFlow j')⁻ = (1 - m)⁻¹ • ((divFlow j)⁻ - m • basisVec sw₀.1.dst) ∧
      (∀ e : Edge G, j' e = (1 - m)⁻¹ * (j e - m * (sw₀.1.edgeCount e : ℝ))) ∧
      smirnovMeas j' < smirnovMeas j := by
  let m : ℝ := min ((smirnovEdgeSet j).inf' hEdge_ne j)
    (min ((smirnovPosSet j).inf' hsPos_ne (divFlow j)⁺)
      ((smirnovNegSet j).inf' hsNeg_ne (divFlow j)⁻))
  have hm_pos : 0 < m := lt_min
    ((Finset.lt_inf'_iff hEdge_ne).2 fun e he ↦
      let ⟨sw, hswP, hswm⟩ := mem_smirnovEdgeSet_iff.1 he; hswP.1 e hswm)
    (lt_min ((Finset.lt_inf'_iff hsPos_ne).2 fun x hx ↦ mem_smirnovPosSet_iff.1 hx)
      ((Finset.lt_inf'_iff hsNeg_ne).2 fun y hy ↦ mem_smirnovNegSet_iff.1 hy))
  obtain ⟨sw₀, hsw₀P, hsw₀_att⟩ := smirnov_pick_walk hj hEdge_ne hsPos_ne hsNeg_ne
  have h1m_pos : 0 < 1 - m := sub_pos.2 hm_lt_one
  have h1m_inv_pos : 0 < (1 - m)⁻¹ := inv_pos.2 h1m_pos
  let j' : Edge G → ℝ := (1 - m)⁻¹ • (j - m • fun e ↦ (sw₀.1.edgeCount e : ℝ))
  have hj'_nonneg : ∀ e : Edge G, 0 ≤ j' e := fun e ↦ by
    dsimp only [j', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    refine mul_nonneg h1m_inv_pos.le (sub_nonneg.2 ?_)
    by_cases he : sw₀.1.memEdge e
    · have heE : e ∈ smirnovEdgeSet j := mem_smirnovEdgeSet_iff.2 ⟨sw₀, hsw₀P, he⟩
      have hcnt : (sw₀.1.edgeCount e : ℝ) ≤ 1 := by
        exact_mod_cast Walk.edgeCount_le_one_of_isSimple sw₀.2 e
      calc m * (sw₀.1.edgeCount e : ℝ) ≤ m * 1 := mul_le_mul_of_nonneg_left hcnt hm_pos.le
        _ ≤ j e := by rw [mul_one]; exact (min_le_left _ _).trans (Finset.inf'_le j heE)
    · have hcnt0 : sw₀.1.edgeCount e = 0 := by
        by_contra hne
        exact he ((Walk.edgeCount_pos_iff_memEdge e sw₀.1).1 (Nat.pos_of_ne_zero hne))
      simp [hcnt0, hj e]
  have hx₀_div : 0 < divFlow j sw₀.1.src := by
    have h := hsw₀P.2.1; rwa [Pi.posPart_apply, posPart_pos_iff] at h
  have hy₀_div : divFlow j sw₀.1.dst < 0 := by
    have h := hsw₀P.2.2; rwa [Pi.negPart_apply, negPart_pos_iff] at h
  have hm_x₀ : m ≤ (divFlow j)⁺ sw₀.1.src := (min_le_right _ _).trans
    ((min_le_left _ _).trans (Finset.inf'_le (divFlow j)⁺ (mem_smirnovPosSet_iff.2 hsw₀P.2.1)))
  have hm_y₀ : m ≤ (divFlow j)⁻ sw₀.1.dst := (min_le_right _ _).trans
    ((min_le_right _ _).trans (Finset.inf'_le (divFlow j)⁻ (mem_smirnovNegSet_iff.2 hsw₀P.2.2)))
  obtain ⟨hpos_eq, hneg_eq⟩ := posPart_negPart_step hm_lt_one hx₀_div hy₀_div hm_x₀ hm_y₀
  have hpos_eq' : (divFlow j')⁺ = (1 - m)⁻¹ • ((divFlow j)⁺ - m • basisVec sw₀.1.src) := hpos_eq
  have hneg_eq' : (divFlow j')⁻ = (1 - m)⁻¹ • ((divFlow j)⁻ - m • basisVec sw₀.1.dst) := hneg_eq
  have hbv_sum : ∀ v : V, ∑ x : V, basisVec v x = 1 := fun v ↦ by
    rw [Finset.sum_eq_single v (fun x _ hx ↦ basisVec_apply_of_ne hx)
      (fun h ↦ absurd (Finset.mem_univ v) h), basisVec_apply_self]
  have hj'pos : (divFlow j')⁺ ∈ ProbDistSet V := by
    rw [mem_probDistSet_iff_sum]; refine ⟨fun _ ↦ posPart_nonneg _, ?_⟩
    simp only [hpos_eq', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, (mem_probDistSet_iff_sum.1 hjpos).2, hbv_sum, mul_one,
      inv_mul_cancel₀ h1m_pos.ne']
  have hj'neg : (divFlow j')⁻ ∈ ProbDistSet V := by
    rw [mem_probDistSet_iff_sum]; refine ⟨fun _ ↦ negPart_nonneg _, ?_⟩
    simp only [hneg_eq', Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, (mem_probDistSet_iff_sum.1 hjneg).2, hbv_sum, mul_one,
      inv_mul_cancel₀ h1m_pos.ne']
  have hsPos_sub : smirnovPosSet j' ⊆ smirnovPosSet j := fun x hx ↦ by
    have hpx : 0 < (divFlow j')⁺ x := mem_smirnovPosSet_iff.1 hx
    rw [hpos_eq', Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hpx
    have hsub : 0 < (divFlow j)⁺ x - m * basisVec sw₀.1.src x :=
      pos_of_mul_pos_right hpx h1m_inv_pos.le
    exact mem_smirnovPosSet_iff.2 (by linarith [mul_nonneg hm_pos.le (basisVec_nonneg sw₀.1.src x)])
  have hsNeg_sub : smirnovNegSet j' ⊆ smirnovNegSet j := fun y hy ↦ by
    have hpy : 0 < (divFlow j')⁻ y := mem_smirnovNegSet_iff.1 hy
    rw [hneg_eq', Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hpy
    have hsub : 0 < (divFlow j)⁻ y - m * basisVec sw₀.1.dst y :=
      pos_of_mul_pos_right hpy h1m_inv_pos.le
    exact mem_smirnovNegSet_iff.2 (by linarith [mul_nonneg hm_pos.le (basisVec_nonneg sw₀.1.dst y)])
  have hj'_pos_imp : ∀ e : Edge G, 0 < j' e → 0 < j e := fun e he ↦ by
    dsimp only [j', Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at he
    have hsub : 0 < j e - m * (sw₀.1.edgeCount e : ℝ) := pos_of_mul_pos_right he h1m_inv_pos.le
    linarith [mul_nonneg hm_pos.le (Nat.cast_nonneg (sw₀.1.edgeCount e) : (0 : ℝ) ≤ _)]
  have hEdge_sub : smirnovEdgeSet j' ⊆ smirnovEdgeSet j := fun e he ↦ by
    obtain ⟨sw, hswP', hswm⟩ := mem_smirnovEdgeSet_iff.1 he
    exact mem_smirnovEdgeSet_iff.2 ⟨sw, ⟨fun e' he' ↦ hj'_pos_imp e' (hswP'.1 e' he'),
      mem_smirnovPosSet_iff.1 (hsPos_sub (mem_smirnovPosSet_iff.2 hswP'.2.1)),
      mem_smirnovNegSet_iff.1 (hsNeg_sub (mem_smirnovNegSet_iff.2 hswP'.2.2))⟩, hswm⟩
  have hmeas_lt : smirnovMeas j' < smirnovMeas j := by
    dsimp only [smirnovMeas]
    have hc1 := Finset.card_le_card hEdge_sub
    have hc2 := Finset.card_le_card hsPos_sub
    have hc3 := Finset.card_le_card hsNeg_sub
    rcases hsw₀_att with ⟨eStar, heStar_m, heStar_eq⟩ | hx₀_eq | hy₀_eq
    · have heq : j eStar = m := heStar_eq
      have heStar_in : eStar ∈ smirnovEdgeSet j := mem_smirnovEdgeSet_iff.2 ⟨sw₀, hsw₀P, heStar_m⟩
      have heStar_not : eStar ∉ smirnovEdgeSet j' := fun h ↦ by
        obtain ⟨sw, hswP', hswm⟩ := mem_smirnovEdgeSet_iff.1 h
        have hpos := hswP'.1 eStar hswm
        have hcnt1 : sw₀.1.edgeCount eStar = 1 := Nat.le_antisymm
          (Walk.edgeCount_le_one_of_isSimple sw₀.2 eStar)
          ((Walk.edgeCount_pos_iff_memEdge eStar sw₀.1).2 heStar_m)
        simp [j', hcnt1, heq] at hpos
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hEdge_sub, fun h ↦ heStar_not (h ▸ heStar_in)⟩)
      omega
    · have heq : (divFlow j)⁺ sw₀.1.src = m := hx₀_eq
      have hx₀_in : sw₀.1.src ∈ smirnovPosSet j := mem_smirnovPosSet_iff.2 hsw₀P.2.1
      have hx₀_not : sw₀.1.src ∉ smirnovPosSet j' := fun h ↦ by
        have hpos : 0 < (divFlow j')⁺ sw₀.1.src := mem_smirnovPosSet_iff.1 h
        rw [hpos_eq', Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          basisVec_apply_self, mul_one, heq, sub_self, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hsPos_sub, fun h ↦ hx₀_not (h ▸ hx₀_in)⟩)
      omega
    · have heq : (divFlow j)⁻ sw₀.1.dst = m := hy₀_eq
      have hy₀_in : sw₀.1.dst ∈ smirnovNegSet j := mem_smirnovNegSet_iff.2 hsw₀P.2.2
      have hy₀_not : sw₀.1.dst ∉ smirnovNegSet j' := fun h ↦ by
        have hpos : 0 < (divFlow j')⁻ sw₀.1.dst := mem_smirnovNegSet_iff.1 h
        rw [hneg_eq', Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          basisVec_apply_self, mul_one, heq, sub_self, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨hsNeg_sub, fun h ↦ hy₀_not (h ▸ hy₀_in)⟩)
      omega
  exact ⟨sw₀, j', hj'_nonneg, hj'pos, hj'neg, hpos_eq', hneg_eq', fun _ ↦ rfl, hmeas_lt⟩

private lemma smirnov_combine_step [Fintype V] {G : Digraph V} {j j' : Edge G → ℝ}
    {m : ℝ} (hm_pos : 0 < m) (hm_lt_one : m < 1) (sw₀ : SimpleWalk G)
    (hpos_eq : (divFlow j')⁺ = (1 - m)⁻¹ • ((divFlow j)⁺ - m • basisVec sw₀.1.src))
    (hneg_eq : (divFlow j')⁻ = (1 - m)⁻¹ • ((divFlow j)⁻ - m • basisVec sw₀.1.dst))
    (hj_eq : ∀ e : Edge G, j' e = (1 - m)⁻¹ * (j e - m * (sw₀.1.edgeCount e : ℝ)))
    {q₀ : Walk G → ℝ}
    (hq₀_feas : q₀ ∈ FeasibleProfiles G (PiCouplings (divFlow j')⁺ (divFlow j')⁻))
    (hq₀_simp : ∀ w : Walk G, 0 < q₀ w → w.IsSimple) (hq₀_fin : HasFiniteFlow q₀)
    (hq₀_le : ∀ e : Edge G, edgeFlow q₀ e ≤ j' e) :
    ∃ q ∈ FeasibleProfiles G (PiCouplings (divFlow j)⁺ (divFlow j)⁻),
      (∀ w : Walk G, 0 < q w → w.IsSimple) ∧ HasFiniteFlow q ∧
        ∀ e : Edge G, edgeFlow q e ≤ j e := by
  have h1m_pos : 0 < 1 - m := sub_pos.2 hm_lt_one
  let q : Walk G → ℝ := (1 - m) • q₀ + m • basisVec sw₀.1
  have hq_prob : q ∈ ProbDistSet (Walk G) := convex_probDistSet (Walk G) hq₀_feas.1
    (basisVec_mem_probDistSet sw₀.1) h1m_pos.le hm_pos.le (by ring)
  have hq_tp : transportPlan q ∈ PiCouplings (divFlow j)⁺ (divFlow j)⁻ := by
    have hs1 : Summable ((1 - m) • q₀) := ⟨(1 - m) * 1, hq₀_feas.1.2.mul_left (1 - m)⟩
    have hs2 : Summable (m • basisVec sw₀.1) :=
      ⟨m * 1, (basisVec_mem_probDistSet sw₀.1).2.mul_left m⟩
    have htp_eq : transportPlan q =
        (1 - m) • transportPlan q₀ + m • basisVec (sw₀.1.src, sw₀.1.dst) := by
      dsimp only [q]
      rw [transportPlan_add hs1 hs2, transportPlan_smul, transportPlan_smul,
        transportPlan_single_walk]
    refine ⟨transportPlan_mem_probDistSet hq_prob, ?_, ?_⟩
    · rw [htp_eq, margSrc_add, margSrc_smul, margSrc_smul, hq₀_feas.2.2.1, hpos_eq,
        margSrc_basisVec_prod]
      ext x; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ h1m_pos.ne', one_mul]; ring
    · rw [htp_eq, margDst_add, margDst_smul, margDst_smul, hq₀_feas.2.2.2, hneg_eq,
        margDst_basisVec_prod]
      ext y; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ h1m_pos.ne', one_mul]; ring
  have hq_simp : ∀ w : Walk G, 0 < q w → w.IsSimple := fun w hw ↦ by
    dsimp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw
    by_cases hqw : 0 < q₀ w
    · exact hq₀_simp w hqw
    · have hle0 : (1 - m) * q₀ w = 0 := by
        rw [le_antisymm (not_lt.1 hqw) (ProbDistSet.nonneg hq₀_feas.1 w), mul_zero]
      rw [hle0, zero_add] at hw
      have hweq : w = sw₀.1 := by
        by_contra hne; simp [basisVec_apply_of_ne hne] at hw
      exact hweq ▸ sw₀.2
  have hbv_fin : HasFiniteFlow (basisVec sw₀.1 : Walk G → ℝ) :=
    hasFiniteFlow_of_simple_support fun w hw ↦ by
      by_contra hns; exact hw (basisVec_apply_of_ne fun h ↦ hns (h ▸ sw₀.2))
  have hq_fin : HasFiniteFlow q :=
    hasFiniteFlow_add (hasFiniteFlow_smul (1 - m) hq₀_fin) (hasFiniteFlow_smul m hbv_fin)
  have hq_le : ∀ e : Edge G, edgeFlow q e ≤ j e := fun e ↦ by
    dsimp only [q]
    rw [edgeFlow_add (hasFiniteFlow_smul (1 - m) hq₀_fin) (hasFiniteFlow_smul m hbv_fin),
      edgeFlow_smul, edgeFlow_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, edgeFlow_single_walk]
    have hle := mul_le_mul_of_nonneg_left ((hq₀_le e).trans_eq (hj_eq e)) h1m_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ h1m_pos.ne', one_mul] at hle; linarith
  exact ⟨q, ⟨hq_prob, hq_tp⟩, hq_simp, hq_fin, hq_le⟩

/-- Smirnov decomposition (`lem:smirnov`): any nonnegative edge flow `i` whose divergence parts
`(divFlow i)⁺` and `(divFlow i)⁻` are probability distributions decomposes into a simple-walk
feasible profile `q ∈ FeasibleProfiles G (PiCouplings (divFlow i)⁺ (divFlow i)⁻)` with
`HasFiniteFlow q` and `edgeFlow q e ≤ i e` for every edge `e`. -/
theorem smirnov_decomposition [Fintype V] {G : Digraph V} {i : Edge G → ℝ}
    (hi : ∀ e : Edge G, 0 ≤ i e) (hpos : (divFlow i)⁺ ∈ ProbDistSet V)
    (hneg : (divFlow i)⁻ ∈ ProbDistSet V) :
    ∃ q ∈ FeasibleProfiles G (PiCouplings (divFlow i)⁺ (divFlow i)⁻),
      (∀ w : Walk G, 0 < q w → w.IsSimple) ∧ HasFiniteFlow q ∧
        ∀ e : Edge G, edgeFlow q e ≤ i e := by
  suffices hgen : ∀ k : ℕ, ∀ j : Edge G → ℝ, (∀ e, 0 ≤ j e) →
      (divFlow j)⁺ ∈ ProbDistSet V → (divFlow j)⁻ ∈ ProbDistSet V → smirnovMeas j = k →
      ∃ q ∈ FeasibleProfiles G (PiCouplings (divFlow j)⁺ (divFlow j)⁻),
        (∀ w : Walk G, 0 < q w → w.IsSimple) ∧ HasFiniteFlow q ∧
          ∀ e : Edge G, edgeFlow q e ≤ j e from
    hgen (smirnovMeas i) i hi hpos hneg rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j hj hjpos hjneg hmeas
    have hsPos_ne : (smirnovPosSet j).Nonempty :=
      let ⟨x, hx⟩ := exists_pos_of_mem_probDistSet hjpos
      ⟨x, mem_smirnovPosSet_iff.2 hx⟩
    have hsNeg_ne : (smirnovNegSet j).Nonempty :=
      let ⟨y, hy⟩ := exists_pos_of_mem_probDistSet hjneg
      ⟨y, mem_smirnovNegSet_iff.2 hy⟩
    have hEdge_ne : (smirnovEdgeSet j).Nonempty := by
      obtain ⟨e, sw, hswP, hswm⟩ := smirnov_edge_exists hj hjpos
      exact ⟨e, mem_smirnovEdgeSet_iff.2 ⟨sw, hswP, hswm⟩⟩
    let mEdge : ℝ := (smirnovEdgeSet j).inf' hEdge_ne j
    let mPos : ℝ := (smirnovPosSet j).inf' hsPos_ne (divFlow j)⁺
    let mNeg : ℝ := (smirnovNegSet j).inf' hsNeg_ne (divFlow j)⁻
    let m : ℝ := min mEdge (min mPos mNeg)
    have hm_pos : 0 < m := lt_min
      ((Finset.lt_inf'_iff hEdge_ne).2 fun e he ↦
        let ⟨sw, hswP, hswm⟩ := mem_smirnovEdgeSet_iff.1 he; hswP.1 e hswm)
      (lt_min ((Finset.lt_inf'_iff hsPos_ne).2 fun x hx ↦ mem_smirnovPosSet_iff.1 hx)
        ((Finset.lt_inf'_iff hsNeg_ne).2 fun y hy ↦ mem_smirnovNegSet_iff.1 hy))
    have hm_le_one : m ≤ 1 := by
      obtain ⟨x₀, hx₀⟩ := hsPos_ne
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        ((Finset.inf'_le (divFlow j)⁺ hx₀).trans (ProbDistSet.le_one hjpos x₀)))
    rcases eq_or_lt_of_le hm_le_one with hm_eq_one | hm_lt_one
    · refine smirnov_base_of_eq_one hj hjpos hjneg (fun e ⟨sw, h1, h2, h3, h4⟩ ↦ ?_)
        (fun x hx ↦ hm_eq_one ▸ (min_le_right _ _).trans ((min_le_left _ _).trans
          (Finset.inf'_le (divFlow j)⁺ (mem_smirnovPosSet_iff.2 hx))))
        (fun y hy ↦ hm_eq_one ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
          (Finset.inf'_le (divFlow j)⁻ (mem_smirnovNegSet_iff.2 hy))))
      exact hm_eq_one ▸ (min_le_left _ _).trans
        (Finset.inf'_le j (mem_smirnovEdgeSet_iff.2 ⟨sw, ⟨h1, h2, h3⟩, h4⟩))
    · obtain ⟨sw₀, j', hj'_nn, hj'pos, hj'neg, hpos_eq, hneg_eq, hj_eq, hmeas_lt⟩ :=
        smirnov_step_reduce hj hjpos hjneg hEdge_ne hsPos_ne hsNeg_ne hm_lt_one
      obtain ⟨q₀, hq₀_feas, hq₀_simp, hq₀_fin, hq₀_le⟩ :=
        ih (smirnovMeas j') (hmeas ▸ hmeas_lt) j' hj'_nn hj'pos hj'neg rfl
      exact smirnov_combine_step hm_pos hm_lt_one sw₀ hpos_eq hneg_eq hj_eq
        hq₀_feas hq₀_simp hq₀_fin hq₀_le

end SmirnovDecomposition

/-! ### 4. Beckmann–Wardrop Equivalence and Coupling Characterization (Section 3.1) -/

section MainEquivalence
variable {V : Type*} {G : Digraph V}

private noncomputable def eraseLoopsFiberEquivSmirnov (G : Digraph V) :
    (Σ sw : SimpleWalk G, {w : Walk G // w.eraseLoops = sw}) ≃ Walk G where
  toFun s := s.2.1
  invFun w := ⟨w.eraseLoops, ⟨w, rfl⟩⟩
  left_inv s := by rcases s with ⟨sw, ⟨w, hw⟩⟩; subst hw; rfl
  right_inv _ := rfl

private noncomputable def eraseLoopsPairFiberEquivSmirnov (G : Digraph V) (p : V × V) :
    (Σ sw : {sw : SimpleWalk G // sw.1.src = p.1 ∧ sw.1.dst = p.2},
        {w : Walk G // w.eraseLoops = sw.1}) ≃
      {w : Walk G // w.src = p.1 ∧ w.dst = p.2} where
  toFun s := ⟨s.2.1,
    by rw [← Walk.eraseLoops_src s.2.1, s.2.2]; exact s.1.2.1,
    by rw [← Walk.eraseLoops_dst s.2.1, s.2.2]; exact s.1.2.2⟩
  invFun w := ⟨⟨w.1.eraseLoops, by simpa using w.2.1, by simpa using w.2.2⟩, ⟨w.1, rfl⟩⟩
  left_inv s := by
    rcases s with ⟨⟨sw, hs, hd⟩, ⟨w, hw⟩⟩
    have hsw : sw = w.eraseLoops := hw.symm; subst hsw; rfl
  right_inv _ := rfl

private lemma monotoneOn_orthant_of_gradWithin_nonneg [Fintype V] {H : (Edge G → ℝ) → ℝ}
    (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hgrad : ∀ i ∈ orthant (Edge G), ∀ e : Edge G, 0 ≤ gradWithin H i e)
    {i j : Edge G → ℝ} (hi : i ∈ orthant (Edge G)) (hj : j ∈ orthant (Edge G))
    (hij : ∀ e : Edge G, i e ≤ j e) : H i ≤ H j := by
  refine monotoneOn_of_fderivWithin_nonneg
    (by rw [← orthant_def (Edge G)]; exact hH.differentiableOn one_ne_zero)
    (fun x hx v hv ↦ ?_) (by rwa [← orthant_def (Edge G)])
    (by rwa [← orthant_def (Edge G)]) hij
  rw [← orthant_def (Edge G)] at hx hv ⊢; rw [fderivWithin_orthant_apply]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hgrad x hx e) (hv e)

private lemma exists_piDiv_profile_isMinOn [Fintype V] {M : Set (V → ℝ)}
    (hMclosed : IsClosed M)
    (hMsub : M ⊆ {f : V → ℝ | f⁺ ∈ ProbDistSet V ∧ f⁻ ∈ ProbDistSet V})
    (hne : {i ∈ orthant (Edge G) | divFlow i ∈ M}.Nonempty)
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hgrad : ∀ i ∈ orthant (Edge G), ∀ e : Edge G, 0 ≤ gradWithin H i e) :
    {q ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q ∧
      IsMinOn (fun q' ↦ H (edgeFlow q'))
        {q' ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q'} q}.Nonempty := by
  classical
  let ext0 : (SimpleWalk G → ℝ) → (Walk G → ℝ) := fun r w ↦
    if hw : w.IsSimple then r ⟨w, hw⟩ else 0
  have hext0_nonneg : ∀ {r : SimpleWalk G → ℝ}, (∀ sw, 0 ≤ r sw) → ∀ w, 0 ≤ ext0 r w := by
    intro r hr w; dsimp only [ext0]; split_ifs; exacts [hr _, le_rfl]
  have hext0_hasSum : ∀ {r : SimpleWalk G → ℝ}, HasSum r 1 → HasSum (ext0 r) 1 := by
    intro r hr
    have hr' : HasSum (ext0 r ∘ Subtype.val) 1 := hr.congr_fun fun sw ↦ by
      dsimp only [Function.comp_apply, ext0]; split_ifs with h <;> [rfl; exact absurd sw.2 h]
    refine (Subtype.coe_injective.hasSum_iff (f := ext0 r) fun w hw ↦ ?_).1 hr'
    have hn : ¬ w.IsSimple := fun h ↦ hw ⟨⟨w, h⟩, rfl⟩; simp [ext0, hn]
  have hext0_tp : ∀ (r : SimpleWalk G → ℝ) (p : V × V),
      transportPlan (ext0 r) p =
        ∑ sw : {sw : SimpleWalk G // sw.1.src = p.1 ∧ sw.1.dst = p.2}, r sw.1 := by
    intro r p; rw [transportPlan_def]
    let ι : {sw : SimpleWalk G // sw.1.src = p.1 ∧ sw.1.dst = p.2} →
        {w : Walk G // w.src = p.1 ∧ w.dst = p.2} := fun sw ↦ ⟨sw.1.1, sw.2⟩
    have hι : Function.Injective ι := fun a b hab ↦ Subtype.ext (Subtype.ext
      (congrArg (fun s : {w : Walk G // w.src = p.1 ∧ w.dst = p.2} ↦ s.1) hab))
    have hsupp : Function.support (fun w : {w : Walk G // w.src = p.1 ∧ w.dst = p.2} ↦ ext0 r w.1) ⊆
        Set.range ι := by
      intro w hw; by_contra hnot
      have hn : ¬ w.1.IsSimple := fun h ↦ hnot ⟨⟨⟨w.1, h⟩, w.2⟩, Subtype.ext rfl⟩
      exact (Function.mem_support.1 hw) (by simp [ext0, hn])
    rw [← hι.tsum_eq hsupp, tsum_fintype]
    exact Finset.sum_congr rfl fun sw _ ↦ by simp [ι, ext0, sw.1.2]
  have hext0_edgeFlow : ∀ (r : SimpleWalk G → ℝ) (e : Edge G),
      edgeFlow (ext0 r) e = ∑ sw : SimpleWalk G, (sw.1.edgeCount e : ℝ) * r sw := by
    intro r e; rw [edgeFlow_def]
    have hsupp : Function.support (fun w : Walk G ↦ (w.edgeCount e : ℝ) * ext0 r w) ⊆
        Set.range (Subtype.val : SimpleWalk G → Walk G) := by
      intro w hw; by_contra hnot
      have hn : ¬ w.IsSimple := fun h ↦ hnot ⟨⟨w, h⟩, rfl⟩
      exact (Function.mem_support.1 hw) (by simp [ext0, hn])
    rw [← Subtype.coe_injective.tsum_eq hsupp, tsum_fintype]
    exact Finset.sum_congr rfl fun sw _ ↦ by simp [ext0, sw.2]
  let K : Set (SimpleWalk G → ℝ) :=
    {r ∈ ProbDistSet (SimpleWalk G) | transportPlan (ext0 r) ∈ PiDiv M}
  have hK_ne : K.Nonempty := by
    obtain ⟨i₀, hi₀_orth, hi₀_M⟩ := hne
    obtain ⟨q₀, hq₀_feas, hq₀_simp, _, _⟩ :=
      smirnov_decomposition hi₀_orth (hMsub hi₀_M).1 (hMsub hi₀_M).2
    have hq₀_piDiv : q₀ ∈ FeasibleProfiles G (PiDiv M) :=
      ⟨hq₀_feas.1, iUnion_piCouplings_posPart_negPart_subset M
        (Set.mem_iUnion₂.2 ⟨divFlow i₀, hi₀_M, hq₀_feas.2⟩)⟩
    let r₀ : SimpleWalk G → ℝ := fun sw ↦ q₀ sw.1
    have hext_eq : ext0 r₀ = q₀ := by
      ext w; dsimp only [ext0, r₀]; split_ifs with hw
      · rfl
      · exact (le_antisymm (not_lt.1 fun hlt ↦ hw (hq₀_simp w hlt))
          (ProbDistSet.nonneg hq₀_feas.1 w)).symm
    have hr₀_mem : r₀ ∈ ProbDistSet (SimpleWalk G) := by
      refine ⟨fun sw ↦ ProbDistSet.nonneg hq₀_feas.1 sw.1, ?_⟩
      refine (Subtype.coe_injective.hasSum_iff (f := q₀) fun w hw ↦ ?_).2
        (ProbDistSet.hasSum hq₀_feas.1)
      have hn : ¬ w.IsSimple := fun h ↦ hw ⟨⟨w, h⟩, rfl⟩
      exact le_antisymm (not_lt.1 fun hlt ↦ hn (hq₀_simp w hlt)) (ProbDistSet.nonneg hq₀_feas.1 w)
    exact ⟨r₀, hr₀_mem, by rw [hext_eq]; exact hq₀_piDiv.2⟩
  have htp_cont : Continuous (fun r : SimpleWalk G → ℝ ↦ transportPlan (ext0 r)) := by
    refine continuous_pi fun p ↦ ?_; simp_rw [hext0_tp _ p]; fun_prop
  have hflow_cont : Continuous (fun r : SimpleWalk G → ℝ ↦ edgeFlow (ext0 r)) := by
    refine continuous_pi fun e ↦ ?_; simp_rw [hext0_edgeFlow _ e]; fun_prop
  have hK_compact : IsCompact K := isCompact_probDistSet.of_isClosed_subset
    (isCompact_probDistSet.isClosed.inter ((isClosed_piDiv hMclosed).preimage htp_cont))
    (fun _ hr ↦ hr.1)
  have hH_cont : ContinuousOn (fun r : SimpleWalk G → ℝ ↦ H (edgeFlow (ext0 r))) K :=
    hH.continuousOn.comp hflow_cont.continuousOn
      fun r hr e ↦ edgeFlow_nonneg (hext0_nonneg (ProbDistSet.nonneg hr.1)) e
  obtain ⟨rStar, hrStar_mem, hrStar_min⟩ := hK_compact.exists_isMinOn hK_ne hH_cont
  let qStar : Walk G → ℝ := ext0 rStar
  have hqStar_feas : qStar ∈ FeasibleProfiles G (PiDiv M) :=
    ⟨⟨hext0_nonneg (ProbDistSet.nonneg hrStar_mem.1),
      hext0_hasSum (ProbDistSet.hasSum hrStar_mem.1)⟩, hrStar_mem.2⟩
  have hqStar_fin : HasFiniteFlow qStar := hasFiniteFlow_of_simple_support fun w hw ↦ by
    by_contra hn; apply hw; simp [qStar, ext0, hn]
  have hqStar_min : IsMinOn (fun q' ↦ H (edgeFlow q'))
      {q' ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q'} qStar := by
    rintro q ⟨hq, hfin⟩
    let rPush : SimpleWalk G → ℝ := fun sw ↦ ∑' w : {w : Walk G // w.eraseLoops = sw}, q w.1
    have hrPush_nonneg : ∀ sw : SimpleWalk G, 0 ≤ rPush sw :=
      fun sw ↦ tsum_nonneg fun w ↦ ProbDistSet.nonneg hq.1 w.1
    have hrPush_hasSum : HasSum rPush 1 := by
      have hs : Summable fun s : Σ sw : SimpleWalk G, {w : Walk G // w.eraseLoops = sw} ↦
          q s.2.1 :=
        (ProbDistSet.summable hq.1).comp_injective (eraseLoopsFiberEquivSmirnov G).injective
      have hhas := (eraseLoopsFiberEquivSmirnov G).hasSum_iff.2 (ProbDistSet.hasSum hq.1)
      exact hhas.sigma fun sw ↦ (hs.comp_injective sigma_mk_injective).hasSum
    have hrPush_tp : transportPlan (ext0 rPush) = transportPlan q := by
      ext p; rw [hext0_tp, transportPlan_def]
      have heq := (eraseLoopsPairFiberEquivSmirnov G p).tsum_eq
        (fun w : {w : Walk G // w.src = p.1 ∧ w.dst = p.2} ↦ q w.1)
      simp only [eraseLoopsPairFiberEquivSmirnov, Equiv.coe_fn_mk] at heq
      have hs : Summable fun s :
          Σ sw : {sw : SimpleWalk G // sw.1.src = p.1 ∧ sw.1.dst = p.2},
            {w : Walk G // w.eraseLoops = sw.1} ↦ q s.2.1 :=
        ((ProbDistSet.summable hq.1).comp_injective Subtype.coe_injective).comp_injective
          (eraseLoopsPairFiberEquivSmirnov G p).injective
      rw [← heq, hs.tsum_sigma' (fun _ ↦ hs.comp_injective sigma_mk_injective), tsum_fintype]
    have hrPush_le_flow : ∀ e : Edge G, edgeFlow (ext0 rPush) e ≤ edgeFlow q e := by
      intro e; rw [hext0_edgeFlow, edgeFlow_def]
      have heq := (eraseLoopsFiberEquivSmirnov G).tsum_eq
        (fun w : Walk G ↦ (w.edgeCount e : ℝ) * q w)
      simp only [eraseLoopsFiberEquivSmirnov, Equiv.coe_fn_mk] at heq
      have hs : Summable fun s : Σ sw : SimpleWalk G, {w : Walk G // w.eraseLoops = sw} ↦
          (s.2.1.edgeCount e : ℝ) * q s.2.1 :=
        (hfin e).comp_injective (eraseLoopsFiberEquivSmirnov G).injective
      rw [← heq, hs.tsum_sigma' (fun _ ↦ hs.comp_injective sigma_mk_injective), tsum_fintype]
      refine Finset.sum_le_sum fun sw _ ↦ ?_
      have hsw_summ : Summable fun w : {w : Walk G // w.eraseLoops = sw} ↦ q w.1 :=
        (ProbDistSet.summable hq.1).comp_injective Subtype.coe_injective
      rw [← tsum_mul_left]
      refine (hsw_summ.mul_left _).tsum_le_tsum (fun w ↦ ?_) (hs.comp_injective sigma_mk_injective)
      have hw : (w.1.eraseLoops : Walk G) = sw.1 := congrArg Subtype.val w.2
      have hle_cnt : (sw.1.edgeCount e : ℝ) ≤ (w.1.edgeCount e : ℝ) := by
        exact_mod_cast (by rw [← hw]; exact Walk.eraseLoops_edgeCount_le w.1 e)
      exact mul_le_mul_of_nonneg_right hle_cnt (ProbDistSet.nonneg hq.1 w.1)
    exact (hrStar_min ⟨⟨hrPush_nonneg, hrPush_hasSum⟩, hrPush_tp ▸ hq.2⟩).trans
      (monotoneOn_orthant_of_gradWithin_nonneg hH hgrad
        (fun e ↦ edgeFlow_nonneg (hext0_nonneg hrPush_nonneg) e)
        (fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq.1) e) hrPush_le_flow)
  exact ⟨qStar, hqStar_feas, hqStar_fin, hqStar_min⟩

/-- Equivalence between the Beckmann problem and potential flow optimization over `PiDiv M`
(`thm:equiv_opt`): when `M ⊆ {f | f⁺, f⁻ ∈ ProbDistSet V}` is closed, `{i ≥ 0 | divFlow i ∈ M}`
is nonempty, and `H` is `C¹` on `orthant (Edge G)` with `0 ≤ gradWithin H`, both minimizer sets
are nonempty, their optimal values coincide, and the profile minimizers are precisely the feasible
finite-flow profiles dominated componentwise in edge flow by some Beckmann minimizer. -/
theorem beckmann_equiv_opt [Fintype V] {M : Set (V → ℝ)} (hMclosed : IsClosed M)
    (hMsub : M ⊆ {f : V → ℝ | f⁺ ∈ ProbDistSet V ∧ f⁻ ∈ ProbDistSet V})
    (hne : {i ∈ orthant (Edge G) | divFlow i ∈ M}.Nonempty)
    {H : (Edge G → ℝ) → ℝ} (hH : ContDiffOn ℝ 1 H (orthant (Edge G)))
    (hgrad : ∀ i ∈ orthant (Edge G), ∀ e : Edge G, 0 ≤ gradWithin H i e) :
    (BeckmannMinimizers G M H).Nonempty ∧
      {q ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q ∧
        IsMinOn (fun q' ↦ H (edgeFlow q'))
          {q' ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q'} q}.Nonempty ∧
      sInf (H '' {i ∈ orthant (Edge G) | divFlow i ∈ M}) =
        sInf ((fun q ↦ H (edgeFlow q)) ''
          {q ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q}) ∧
      {q ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q ∧
        IsMinOn (fun q' ↦ H (edgeFlow q'))
          {q' ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q'} q} =
        ⋃ iStar ∈ BeckmannMinimizers G M H,
          {qStar ∈ FeasibleProfiles G (PiDiv M) |
            HasFiniteFlow qStar ∧ ∀ e : Edge G, edgeFlow qStar e ≤ iStar e} := by
  have hmono : ∀ {i j : Edge G → ℝ}, i ∈ orthant (Edge G) → j ∈ orthant (Edge G) →
      (∀ e : Edge G, i e ≤ j e) → H i ≤ H j :=
    fun hi hj hij ↦ monotoneOn_orthant_of_gradWithin_nonneg hH hgrad hi hj hij
  have hQ_to_BP : ∀ {qStar : Walk G → ℝ}, qStar ∈ FeasibleProfiles G (PiDiv M) →
      HasFiniteFlow qStar →
      IsMinOn (fun q' ↦ H (edgeFlow q'))
        {q' ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q'} qStar →
      edgeFlow qStar ∈ BeckmannMinimizers G M H := by
    intro qStar hqStar hfinStar hminStar
    refine ⟨fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hqStar.1) e,
      (mem_feasibleProfiles_piDiv_iff hqStar.1 hfinStar).1 hqStar, ?_⟩
    rintro j ⟨hj_orth, hj_M⟩
    obtain ⟨q, hq_feas, _, hq_fin, hq_le⟩ :=
      smirnov_decomposition hj_orth (hMsub hj_M).1 (hMsub hj_M).2
    have hq_piDiv : q ∈ FeasibleProfiles G (PiDiv M) :=
      ⟨hq_feas.1, iUnion_piCouplings_posPart_negPart_subset M
        (Set.mem_iUnion₂.2 ⟨divFlow j, hj_M, hq_feas.2⟩)⟩
    exact (hminStar ⟨hq_piDiv, hq_fin⟩).trans
      (hmono (fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq_feas.1) e) hj_orth hq_le)
  obtain ⟨qStar, hqStar_feas, hfinStar, hminStar⟩ :=
    exists_piDiv_profile_isMinOn hMclosed hMsub hne hH hgrad
  have hiStar_BP : edgeFlow qStar ∈ BeckmannMinimizers G M H :=
    hQ_to_BP hqStar_feas hfinStar hminStar
  have hsInf_eq :
      sInf (H '' {i ∈ orthant (Edge G) | divFlow i ∈ M}) =
        sInf ((fun q ↦ H (edgeFlow q)) ''
          {q ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q}) := by
    have hbdd_BP : BddBelow (H '' {i ∈ orthant (Edge G) | divFlow i ∈ M}) :=
      ⟨H (edgeFlow qStar), fun _ ⟨_, hi, heq⟩ ↦ heq ▸ hiStar_BP.2.2 hi⟩
    have hbdd_Q : BddBelow ((fun q ↦ H (edgeFlow q)) ''
        {q ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q}) :=
      ⟨H (edgeFlow qStar), fun _ ⟨_, hq, heq⟩ ↦ heq ▸ hminStar hq⟩
    have h1 : sInf (H '' {i ∈ orthant (Edge G) | divFlow i ∈ M}) = H (edgeFlow qStar) :=
      le_antisymm
        (csInf_le hbdd_BP ⟨edgeFlow qStar, ⟨hiStar_BP.1, hiStar_BP.2.1⟩, rfl⟩)
        (le_csInf (hne.image H) fun _ ⟨_, hi, heq⟩ ↦ heq ▸ hiStar_BP.2.2 hi)
    have h2 : sInf ((fun q ↦ H (edgeFlow q)) ''
        {q ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q}) = H (edgeFlow qStar) :=
      le_antisymm
        (csInf_le hbdd_Q ⟨qStar, ⟨hqStar_feas, hfinStar⟩, rfl⟩)
        (le_csInf (Set.Nonempty.image _ ⟨qStar, hqStar_feas, hfinStar⟩)
          fun _ ⟨_, hq, heq⟩ ↦ heq ▸ hminStar hq)
    exact h1.trans h2.symm
  have hset_eq :
      {q ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q ∧
        IsMinOn (fun q' ↦ H (edgeFlow q'))
          {q' ∈ FeasibleProfiles G (PiDiv M) | HasFiniteFlow q'} q} =
        ⋃ iStar ∈ BeckmannMinimizers G M H,
          {qStar ∈ FeasibleProfiles G (PiDiv M) |
            HasFiniteFlow qStar ∧ ∀ e : Edge G, edgeFlow qStar e ≤ iStar e} := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hq, hfin, hmin⟩
      exact ⟨edgeFlow q, hQ_to_BP hq hfin hmin, hq, hfin, fun _ ↦ le_rfl⟩
    · rintro ⟨iStar, hiStar, hq, hfin, hle⟩
      refine ⟨hq, hfin, fun q' ⟨hq', hfin'⟩ ↦ ?_⟩
      exact (hmono (fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq.1) e) hiStar.1 hle).trans
        (hiStar.2.2 ⟨fun e ↦ edgeFlow_nonneg (ProbDistSet.nonneg hq'.1) e,
          (mem_feasibleProfiles_piDiv_iff hq'.1 hfin').1 hq'⟩)
  exact ⟨⟨edgeFlow qStar, hiStar_BP⟩, ⟨qStar, hqStar_feas, hfinStar, hminStar⟩, hsInf_eq, hset_eq⟩

/-- Characterization of coupling sets realized as `PiDiv M` (`lem:pim`): a subset
`Γ ⊆ ProbDistSet (V × V)` equals `PiDiv M` for some `M : Set (V → ℝ)` if and only if `Γ` is
closed under adding elements of `ker (margSrc - margDst)` while remaining in
`ProbDistSet (V × V)`. -/
theorem exists_piDiv_eq_iff [Fintype V] {Γ : Set (V × V → ℝ)}
    (hΓ : Γ ⊆ ProbDistSet (V × V)) :
    (∃ M : Set (V → ℝ), Γ = PiDiv M) ↔
      ∀ γ ∈ Γ, ∀ γ' ∈ ProbDistSet (V × V),
        margSrc γ' - margDst γ' = margSrc γ - margDst γ → γ' ∈ Γ := by
  constructor
  · rintro ⟨M, rfl⟩ γ hγ γ' hγ' heq; exact ⟨hγ', heq ▸ hγ.2⟩
  · intro hclosed
    refine ⟨(fun γ ↦ margSrc γ - margDst γ) '' Γ, ?_⟩
    ext γ'
    exact ⟨fun hγ' ↦ ⟨hΓ hγ', γ', hγ', rfl⟩,
      fun ⟨hγ'P, γ, hγ, heq⟩ ↦ hclosed γ hγ γ' hγ'P heq.symm⟩

end MainEquivalence

end Papers.arxiv_2503_21039
