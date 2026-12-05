module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.Setting
public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Capacitance Potentials and Resonator Domain Geometry

Explicit piecewise-affine capacitance potentials $V_j : \mathbb{R} \to \mathbb{R}$, $C^\infty$
exterior regularity, Sturm--Liouville formulation on
$\mathbb{R} \setminus \overline{\mathcal{D}}$, existence, and uniqueness for
`IsCapacitancePotential` in Section 2.1 of Ammari, Barandun, Thalhammer, and Uhlmann, *Competing
edge and bulk localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`).

## Main declarations

- `isOpen_domain`, `closure_domain_eq`, `mem_compl_closure_domain_iff`: domain geometry and
  complement decomposition of $\mathbb{R} \setminus \overline{\mathcal{D}}$.
- `IsCoupledResonanceSolution`, `IsCapacitancePotential`: piecewise-$C^2$ coupled Sturm--Liouville
  resonance system and capacitance potential predicate.
- `capacitancePotential`, `contDiffOn_capacitancePotential`,
  `isSturmLiouvilleSolOn_capacitancePotential`, `isCapacitancePotential_capacitancePotential`,
  `eq_capacitancePotential_of_isCapacitancePotential`: existence, Sturm--Liouville bridge,
  uniqueness, and partition of unity for capacitance potentials $V_j$.

## Source correspondence

- `\label{eq:coupled ods}` (`main.tex:136-151`) and `\label{eq: def V_i}` (`main.tex:188-195`):
  Section 2.1.

## Formalization notes

- `IsCoupledResonanceSolution` and `IsCapacitancePotential` include `ContDiffOn ℝ 2` regularity
  on $\mathcal{D} \cup (\mathbb{R} \setminus \overline{\mathcal{D}})$ and
  $\mathbb{R} \setminus \overline{\mathcal{D}}$, respectively, matching the classical
  second-derivative ODEs.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2507_02096

/-! ### PDE and Capacitance Potential Predicates -/

/-- Coupled one-dimensional Sturm--Liouville resonance system at frequency $\omega \in \mathbb{C}$,
background wave speed $v > 0$, and density contrast $\delta > 0$, with piecewise-$C^2$ regularity on
$\mathcal{D} \cup (\mathbb{R} \setminus \overline{\mathcal{D}})$. -/
def IsCoupledResonanceSolution {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v delta : ℝ)
    (omega : ℂ) (u : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 u (c.domain ∪ (closure c.domain)ᶜ) ∧
  (∀ i : Fin N, ∀ x ∈ c.resonatorInterval i,
    deriv (deriv u) x + (c.gamma i : ℂ) * deriv u x +
      (omega ^ 2 / ((c.speed i : ℂ) ^ 2)) * u x = 0) ∧
  (∀ x ∈ (closure c.domain)ᶜ,
    deriv (deriv u) x + (omega ^ 2 / ((v : ℂ) ^ 2)) * u x = 0) ∧
  Continuous u ∧
  (∀ i : Fin N, ∃ duL : ℂ,
    Filter.Tendsto (deriv u) (nhdsWithin (c.leftEndpoint i) (Set.Iio (c.leftEndpoint i)))
      (nhds duL) ∧
    Filter.Tendsto (deriv u) (nhdsWithin (c.leftEndpoint i) (Set.Ioi (c.leftEndpoint i)))
      (nhds ((delta : ℂ) * duL))) ∧
  (∀ i : Fin N, ∃ duR : ℂ,
    Filter.Tendsto (deriv u) (nhdsWithin (c.rightEndpoint i) (Set.Ioi (c.rightEndpoint i)))
      (nhds duR) ∧
    Filter.Tendsto (deriv u) (nhdsWithin (c.rightEndpoint i) (Set.Iio (c.rightEndpoint i)))
      (nhds ((delta : ℂ) * duR))) ∧
  (∀ x < c.leftEndpoint ⟨0, hN⟩,
    deriv u x + Complex.I * (omega / (v : ℂ)) * u x = 0) ∧
  (∀ x > c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
    deriv u x - Complex.I * (omega / (v : ℂ)) * u x = 0)

lemma isCoupledResonanceSolution_def {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v delta : ℝ)
    (omega : ℂ) (u : ℝ → ℂ) :
    IsCoupledResonanceSolution hN c v delta omega u ↔
      ContDiffOn ℝ 2 u (c.domain ∪ (closure c.domain)ᶜ) ∧
      (∀ i : Fin N, ∀ x ∈ c.resonatorInterval i,
        deriv (deriv u) x + (c.gamma i : ℂ) * deriv u x +
          (omega ^ 2 / ((c.speed i : ℂ) ^ 2)) * u x = 0) ∧
      (∀ x ∈ (closure c.domain)ᶜ,
        deriv (deriv u) x + (omega ^ 2 / ((v : ℂ) ^ 2)) * u x = 0) ∧
      Continuous u ∧
      (∀ i : Fin N, ∃ duL : ℂ,
        Filter.Tendsto (deriv u) (nhdsWithin (c.leftEndpoint i) (Set.Iio (c.leftEndpoint i)))
          (nhds duL) ∧
        Filter.Tendsto (deriv u) (nhdsWithin (c.leftEndpoint i) (Set.Ioi (c.leftEndpoint i)))
          (nhds ((delta : ℂ) * duL))) ∧
      (∀ i : Fin N, ∃ duR : ℂ,
        Filter.Tendsto (deriv u) (nhdsWithin (c.rightEndpoint i) (Set.Ioi (c.rightEndpoint i)))
          (nhds duR) ∧
        Filter.Tendsto (deriv u) (nhdsWithin (c.rightEndpoint i) (Set.Iio (c.rightEndpoint i)))
          (nhds ((delta : ℂ) * duR))) ∧
      (∀ x < c.leftEndpoint ⟨0, hN⟩,
        deriv u x + Complex.I * (omega / (v : ℂ)) * u x = 0) ∧
      (∀ x > c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
        deriv u x - Complex.I * (omega / (v : ℂ)) * u x = 0) := by rfl

/-- The $j$-th capacitance potential $V_j : \mathbb{R} \to \mathbb{R}$, continuous globally,
$C^2$-harmonic on $\mathbb{R} \setminus \overline{\mathcal{D}}$ with $V_j|_{D_i} = \delta_{ij}$,
and bounded at infinity. -/
def IsCapacitancePotential {N : ℕ} (c : ResonatorChain N) (j : Fin N) (Vj : ℝ → ℝ) : Prop :=
  Continuous Vj ∧
  ContDiffOn ℝ 2 Vj (closure c.domain)ᶜ ∧
  (∀ i : Fin N, ∀ x ∈ c.resonatorInterval i, Vj x = if i = j then 1 else 0) ∧
  (∀ x ∈ (closure c.domain)ᶜ, deriv (deriv Vj) x = 0) ∧
  Bornology.IsBounded (Set.range Vj)

lemma isCapacitancePotential_def {N : ℕ} (c : ResonatorChain N) (j : Fin N) (Vj : ℝ → ℝ) :
    IsCapacitancePotential c j Vj ↔
      Continuous Vj ∧
      ContDiffOn ℝ 2 Vj (closure c.domain)ᶜ ∧
      (∀ i : Fin N, ∀ x ∈ c.resonatorInterval i, Vj x = if i = j then 1 else 0) ∧
      (∀ x ∈ (closure c.domain)ᶜ, deriv (deriv Vj) x = 0) ∧
      Bornology.IsBounded (Set.range Vj) := by rfl

/-! ### Endpoint Ordering and Domain Complement Structure -/

lemma rightEndpoint_lt_leftEndpoint_of_lt {N : ℕ} (c : ResonatorChain N) {i k : Fin N}
    (hik : i < k) : c.rightEndpoint i < c.leftEndpoint k := by
  have hmem : i ∈ Finset.filter (· < k) Finset.univ := by simp [hik]
  have hsub : Finset.filter (· < i) Finset.univ ⊆
      (Finset.filter (· < k) Finset.univ).erase i := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq] at hm ⊢
    exact ⟨hm.ne, hm.trans hik⟩
  have hsum_le : ∑ m ∈ Finset.filter (· < i) Finset.univ, (c.ell m + c.spacing m) ≤
      ∑ m ∈ (Finset.filter (· < k) Finset.univ).erase i, (c.ell m + c.spacing m) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
      add_nonneg (c.ell_pos m).le (c.spacing_pos m).le
  have hsplit := Finset.add_sum_erase (Finset.filter (· < k) Finset.univ)
    (fun m ↦ c.ell m + c.spacing m) hmem
  rw [c.rightEndpoint_def, c.leftEndpoint_def, c.leftEndpoint_def]
  linarith [c.spacing_pos i]

lemma leftEndpoint_strictMono {N : ℕ} (c : ResonatorChain N) :
    StrictMono c.leftEndpoint := fun i _ hik ↦
  (c.leftEndpoint_lt_rightEndpoint i).trans (rightEndpoint_lt_leftEndpoint_of_lt c hik)

lemma rightEndpoint_strictMono {N : ℕ} (c : ResonatorChain N) :
    StrictMono c.rightEndpoint := fun _ k hik ↦
  (rightEndpoint_lt_leftEndpoint_of_lt c hik).trans (c.leftEndpoint_lt_rightEndpoint k)

lemma isOpen_domain {N : ℕ} (c : ResonatorChain N) : IsOpen c.domain := by
  rw [c.domain_def]
  exact isOpen_iUnion fun i ↦ by rw [c.resonatorInterval_def]; exact isOpen_Ioo

lemma closure_domain_eq {N : ℕ} (c : ResonatorChain N) :
    closure c.domain = ⋃ i : Fin N, Icc (c.leftEndpoint i) (c.rightEndpoint i) := by
  rw [c.domain_def, closure_iUnion_of_finite]
  refine iUnion_congr fun i ↦ ?_
  rw [c.resonatorInterval_def, closure_Ioo (c.leftEndpoint_lt_rightEndpoint i).ne]

lemma mem_compl_closure_domain_iff {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (x : ℝ) :
    x ∈ (closure c.domain)ᶜ ↔
      x < c.leftEndpoint ⟨0, hN⟩ ∨
      c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ < x ∨
      ∃ r : Fin (N - 1),
        x ∈ Ioo (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
          (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩) := by
  rw [mem_compl_iff, closure_domain_eq, mem_iUnion]
  push Not
  constructor
  · intro hx
    by_cases hleft : x < c.leftEndpoint ⟨0, hN⟩
    · exact Or.inl hleft
    · by_cases hright : c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ < x
      · exact Or.inr (Or.inl hright)
      · right; right
        push Not at hleft hright
        have hb0 : c.rightEndpoint ⟨0, hN⟩ < x := by
          by_contra hle; push Not at hle; exact hx ⟨0, hN⟩ ⟨hleft, hle⟩
        let S := Finset.filter (fun i : Fin N ↦ c.rightEndpoint i < x) Finset.univ
        have hS_ne : S.Nonempty := ⟨⟨0, hN⟩, by simp [S, hb0]⟩
        let m := S.max' hS_ne
        have hm_lt_N : (m : ℕ) < N := m.2
        have hm_lt : c.rightEndpoint m < x := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
        have hm_not_last : (m : ℕ) + 1 < N := by
          by_contra hge
          have hmeq : m = ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by ext; dsimp; omega
          rw [hmeq] at hm_lt; linarith
        refine ⟨⟨m, by omega⟩, hm_lt, ?_⟩
        by_contra hge_a; push Not at hge_a
        have hle_b : x ≤ c.rightEndpoint ⟨(m : ℕ) + 1, hm_not_last⟩ := by
          by_contra hgt_b; push Not at hgt_b
          have hle_max := Finset.le_max' S ⟨(m : ℕ) + 1, hm_not_last⟩ (by simp [S, hgt_b])
          simp only [Fin.le_def] at hle_max; omega
        exact hx ⟨(m : ℕ) + 1, hm_not_last⟩ ⟨hge_a, hle_b⟩
  · intro hx i hxi
    rcases hx with hlt | hgt | ⟨r, hr1, hr2⟩
    · have h0 : c.leftEndpoint ⟨0, hN⟩ ≤ c.leftEndpoint i :=
        (leftEndpoint_strictMono c).monotone (by simp [Fin.le_def])
      linarith [hxi.1]
    · have hlast : c.rightEndpoint i ≤ c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ :=
        (rightEndpoint_strictMono c).monotone (by have := i.2; simp [Fin.le_def]; omega)
      linarith [hxi.2]
    · by_cases hir : (i : ℕ) ≤ (r : ℕ)
      · have hbi : c.rightEndpoint i ≤ c.rightEndpoint ⟨r, by have := r.2; omega⟩ :=
          (rightEndpoint_strictMono c).monotone (by simp [Fin.le_def, hir])
        linarith [hxi.2]
      · have hai : c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩ ≤ c.leftEndpoint i :=
          (leftEndpoint_strictMono c).monotone (by simp [Fin.le_def]; omega)
        linarith [hxi.1]

/-! ### Capacitance Potentials -/

private def unitRamp (a s x : ℝ) : ℝ := max 0 (min 1 ((x - a) / s))

private lemma unitRamp_of_le {a s x : ℝ} (hs : 0 < s) (hx : x ≤ a) : unitRamp a s x = 0 := by
  unfold unitRamp
  have hdiv : (x - a) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hs.le
  rw [min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]

private lemma unitRamp_of_ge {a s x : ℝ} (hs : 0 < s) (hx : a + s ≤ x) : unitRamp a s x = 1 := by
  unfold unitRamp
  have hdiv : 1 ≤ (x - a) / s := (le_div_iff₀ hs).mpr (by linarith)
  rw [min_eq_left hdiv, max_eq_right zero_le_one]

private lemma unitRamp_of_mem_Icc {a s x : ℝ} (hs : 0 < s) (hx0 : a ≤ x) (hx1 : x ≤ a + s) :
    unitRamp a s x = (x - a) / s := by
  unfold unitRamp
  have h0 : 0 ≤ (x - a) / s := div_nonneg (sub_nonneg.mpr hx0) hs.le
  have h1 : (x - a) / s ≤ 1 := (div_le_iff₀ hs).mpr (by linarith)
  rw [min_eq_right h1, max_eq_right h0]

private abbrev kro {N : ℕ} (i j : Fin N) : ℝ := if i = j then 1 else 0

private abbrev capDiff {N : ℕ} (j : Fin N) (r : Fin (N - 1)) : ℝ :=
  kro ⟨(r : ℕ) + 1, by have := r.2; omega⟩ j - kro ⟨r, by have := r.2; omega⟩ j

private abbrev capTerm {N : ℕ} (c : ResonatorChain N) (j : Fin N) (r : Fin (N - 1)) (x : ℝ) : ℝ :=
  capDiff j r * unitRamp (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
    (c.spacing ⟨r, by have := r.2; omega⟩) x

/-- Explicit piecewise-affine capacitance potential $V_j : \mathbb{R} \to \mathbb{R}$ equal to
$\delta_{ij}$ on each resonator $[x_i^{\mathsf{L}}, x_i^{\mathsf{R}}]$, affine on each inter-gap,
and constant on $(-\infty, x_0^{\mathsf{L}}]$ and $[x_{N-1}^{\mathsf{R}}, \infty)$. -/
def capacitancePotential {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (j : Fin N) (x : ℝ) : ℝ :=
  (if (⟨0, hN⟩ : Fin N) = j then 1 else 0) +
    ∑ r : Fin (N - 1),
      ((if (⟨(r : ℕ) + 1, by have := r.2; omega⟩ : Fin N) = j then (1 : ℝ) else 0) -
        (if (⟨(r : ℕ), by have := r.2; omega⟩ : Fin N) = j then (1 : ℝ) else 0)) *
      max 0 (min 1 ((x - c.rightEndpoint ⟨r, by have := r.2; omega⟩) /
        c.spacing ⟨r, by have := r.2; omega⟩))

/-- Definitional formula for `capacitancePotential`. -/
lemma capacitancePotential_def {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (j : Fin N) (x : ℝ) :
    capacitancePotential hN c j x =
      (if (⟨0, hN⟩ : Fin N) = j then 1 else 0) +
        ∑ r : Fin (N - 1),
          ((if (⟨(r : ℕ) + 1, by have := r.2; omega⟩ : Fin N) = j then (1 : ℝ) else 0) -
            (if (⟨(r : ℕ), by have := r.2; omega⟩ : Fin N) = j then (1 : ℝ) else 0)) *
          max 0 (min 1 ((x - c.rightEndpoint ⟨r, by have := r.2; omega⟩) /
            c.spacing ⟨r, by have := r.2; omega⟩)) := by rfl

private lemma capacitancePotential_eq_capTerm {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (j : Fin N) (x : ℝ) :
    capacitancePotential hN c j x = kro ⟨0, hN⟩ j + ∑ r : Fin (N - 1), capTerm c j r x := rfl

private lemma telescope_kronecker {N : ℕ} (hN : 0 < N) (j : Fin N) (m : ℕ) (hm : m < N) :
    kro ⟨0, hN⟩ j + ∑ r ∈ Finset.filter (fun r : Fin (N - 1) ↦ (r : ℕ) < m) Finset.univ,
      capDiff j r = kro ⟨m, hm⟩ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    let rm : Fin (N - 1) := ⟨m, by omega⟩
    have hsplit : Finset.filter (fun r : Fin (N - 1) ↦ (r : ℕ) < m + 1) Finset.univ =
        insert rm (Finset.filter (fun r : Fin (N - 1) ↦ (r : ℕ) < m) Finset.univ) := by
      ext r; have := r.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, rm]
      omega
    have hnot : rm ∉ Finset.filter (fun r : Fin (N - 1) ↦ (r : ℕ) < m) Finset.univ := by simp [rm]
    have hih := ih (Nat.lt_of_succ_lt hm)
    rw [hsplit, Finset.sum_insert hnot]; dsimp [rm, capDiff]; linarith

/-- Evaluation of `capacitancePotential` on $(-\infty, x_0^{\mathsf{L}}]$. -/
theorem capacitancePotential_of_le_leftEndpoint_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (j : Fin N) {x : ℝ} (hx : x ≤ c.leftEndpoint ⟨0, hN⟩) :
    capacitancePotential hN c j x = if (⟨0, hN⟩ : Fin N) = j then 1 else 0 := by
  rw [capacitancePotential_eq_capTerm]
  suffices h0 : ∑ r : Fin (N - 1), capTerm c j r x = 0 by simp [h0, kro]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hle : x ≤ c.rightEndpoint ⟨r, by have := r.2; omega⟩ :=
    (hx.trans (c.leftEndpoint_lt_rightEndpoint ⟨0, hN⟩).le).trans
      ((rightEndpoint_strictMono c).monotone (by simp [Fin.le_def]))
  simp [capTerm, unitRamp_of_le (c.spacing_pos _) hle]

/-- Evaluation of `capacitancePotential` on the closed $i$-th resonator $[x_i^{\mathsf{L}},
x_i^{\mathsf{R}}]$. -/
theorem capacitancePotential_of_mem_Icc {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (i j : Fin N) {x : ℝ} (hx : x ∈ Icc (c.leftEndpoint i) (c.rightEndpoint i)) :
    capacitancePotential hN c j x = if i = j then 1 else 0 := by
  rw [capacitancePotential_eq_capTerm,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin (N - 1) ↦ (r : ℕ) < (i : ℕ))]
  have hlow : ∑ r ∈ Finset.filter (fun r : Fin (N - 1) ↦ (r : ℕ) < (i : ℕ)) Finset.univ,
      capTerm c j r x =
      ∑ r ∈ Finset.filter (fun r : Fin (N - 1) ↦ (r : ℕ) < (i : ℕ)) Finset.univ, capDiff j r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hlt := (Finset.mem_filter.mp hr).2
    have hge : c.rightEndpoint ⟨r, by have := r.2; omega⟩ +
        c.spacing ⟨r, by have := r.2; omega⟩ ≤ x := by
      rw [← c.leftEndpoint_succ_eq r (by have := r.2; omega)]
      exact ((leftEndpoint_strictMono c).monotone (by simp [Fin.le_def]; omega)).trans hx.1
    simp [capTerm, unitRamp_of_ge (c.spacing_pos _) hge]
  have hhigh : ∑ r ∈ Finset.filter (fun r : Fin (N - 1) ↦ ¬(r : ℕ) < (i : ℕ)) Finset.univ,
      capTerm c j r x = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
    have hle : x ≤ c.rightEndpoint ⟨r, by have := r.2; omega⟩ :=
      hx.2.trans ((rightEndpoint_strictMono c).monotone (by simp [Fin.le_def, hge]))
    simp [capTerm, unitRamp_of_le (c.spacing_pos _) hle]
  rw [hlow, hhigh, add_zero, telescope_kronecker hN j i i.2]

/-- Affine interpolation formula for `capacitancePotential` on each inter-resonator gap
$[x_r^{\mathsf{R}}, x_{r+1}^{\mathsf{L}}]$. -/
theorem capacitancePotential_of_mem_gap {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (j : Fin N) (r : Fin (N - 1)) {x : ℝ}
    (hx : x ∈ Icc (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
      (c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩)) :
    capacitancePotential hN c j x =
      (1 - (x - c.rightEndpoint ⟨r, by have := r.2; omega⟩) /
          c.spacing ⟨r, by have := r.2; omega⟩) *
        (if (⟨r, by have := r.2; omega⟩ : Fin N) = j then 1 else 0) +
      ((x - c.rightEndpoint ⟨r, by have := r.2; omega⟩) /
          c.spacing ⟨r, by have := r.2; omega⟩) *
        (if (⟨(r : ℕ) + 1, by have := r.2; omega⟩ : Fin N) = j then 1 else 0) := by
  rw [capacitancePotential_eq_capTerm, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have herase : Finset.univ.erase r =
      Finset.filter (fun m : Fin (N - 1) ↦ (m : ℕ) < (r : ℕ)) Finset.univ ∪
        Finset.filter (fun m : Fin (N - 1) ↦ (r : ℕ) < (m : ℕ)) Finset.univ := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
      Finset.mem_filter]
    exact ⟨fun hne ↦ by have : (m : ℕ) ≠ (r : ℕ) := fun h ↦ hne (Fin.ext h); omega,
      by rintro (h | h) heq <;> simp [heq] at h⟩
  have hdisj : Disjoint (Finset.filter (fun m : Fin (N - 1) ↦ (m : ℕ) < (r : ℕ)) Finset.univ)
      (Finset.filter (fun m : Fin (N - 1) ↦ (r : ℕ) < (m : ℕ)) Finset.univ) := by
    rw [Finset.disjoint_filter]; intro m _ h1 h2; omega
  rw [herase, Finset.sum_union hdisj]
  have hlow : ∑ m ∈ Finset.filter (fun m : Fin (N - 1) ↦ (m : ℕ) < (r : ℕ)) Finset.univ,
      capTerm c j m x =
      ∑ m ∈ Finset.filter (fun m : Fin (N - 1) ↦ (m : ℕ) < (r : ℕ)) Finset.univ, capDiff j m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt := (Finset.mem_filter.mp hm).2
    have hge : c.rightEndpoint ⟨m, by have := m.2; omega⟩ +
        c.spacing ⟨m, by have := m.2; omega⟩ ≤ x := by
      rw [← c.leftEndpoint_succ_eq m (by have := m.2; omega)]
      have h1 : c.leftEndpoint ⟨(m : ℕ) + 1, by have := m.2; omega⟩ ≤
          c.leftEndpoint ⟨r, by have := r.2; omega⟩ :=
        (leftEndpoint_strictMono c).monotone (by simp [Fin.le_def]; omega)
      linarith [c.leftEndpoint_lt_rightEndpoint ⟨r, by have := r.2; omega⟩, hx.1]
    simp [capTerm, unitRamp_of_ge (c.spacing_pos _) hge]
  have hhigh : ∑ m ∈ Finset.filter (fun m : Fin (N - 1) ↦ (r : ℕ) < (m : ℕ)) Finset.univ,
      capTerm c j m x = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hgt := (Finset.mem_filter.mp hm).2
    have hle : x ≤ c.rightEndpoint ⟨m, by have := m.2; omega⟩ := by
      have h1 : c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩ ≤
          c.leftEndpoint ⟨m, by have := m.2; omega⟩ :=
        (leftEndpoint_strictMono c).monotone (by simp [Fin.le_def]; omega)
      linarith [c.leftEndpoint_lt_rightEndpoint ⟨m, by have := m.2; omega⟩, hx.2]
    simp [capTerm, unitRamp_of_le (c.spacing_pos _) hle]
  have hmid : unitRamp (c.rightEndpoint ⟨r, by have := r.2; omega⟩)
      (c.spacing ⟨r, by have := r.2; omega⟩) x =
      (x - c.rightEndpoint ⟨r, by have := r.2; omega⟩) / c.spacing ⟨r, by have := r.2; omega⟩ := by
    refine unitRamp_of_mem_Icc (c.spacing_pos _) hx.1 ?_
    rw [← c.leftEndpoint_succ_eq r (by have := r.2; omega)]; exact hx.2
  rw [hlow, hhigh, add_zero]; dsimp [capTerm, capDiff]; rw [hmid]
  have htel := telescope_kronecker hN j r (by have := r.2; omega)
  dsimp [kro] at htel ⊢; linarith

/-- Evaluation of `capacitancePotential` on $[x_{N-1}^{\mathsf{R}}, \infty)$. -/
theorem capacitancePotential_of_rightEndpoint_last_le {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (j : Fin N) {x : ℝ} (hx : c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤ x) :
    capacitancePotential hN c j x =
      if (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) = j then 1 else 0 := by
  rw [capacitancePotential_eq_capTerm]
  have hall : ∑ r : Fin (N - 1), capTerm c j r x =
      ∑ r ∈ Finset.filter (fun r : Fin (N - 1) ↦ (r : ℕ) < N - 1) Finset.univ, capDiff j r := by
    rw [show Finset.filter (fun r : Fin (N - 1) ↦ (r : ℕ) < N - 1) Finset.univ = Finset.univ
      by ext r; simp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hge : c.rightEndpoint ⟨r, by have := r.2; omega⟩ +
        c.spacing ⟨r, by have := r.2; omega⟩ ≤ x := by
      rw [← c.leftEndpoint_succ_eq r (by have := r.2; omega)]
      have h1 : c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩ ≤
          c.leftEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ :=
        (leftEndpoint_strictMono c).monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt r.2))
      linarith [c.leftEndpoint_lt_rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩]
    simp [capTerm, unitRamp_of_ge (c.spacing_pos _) hge]
  rw [hall, telescope_kronecker hN j (N - 1) (Nat.sub_lt hN zero_lt_one)]

/-- Partition of unity $\sum_{j=1}^N V_j(x) = 1$ for all $x \in \mathbb{R}$. -/
theorem sum_capacitancePotential {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (x : ℝ) :
    ∑ j : Fin N, capacitancePotential hN c j x = 1 := by
  simp only [capacitancePotential_eq_capTerm, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hfirst : ∑ j : Fin N, kro ⟨0, hN⟩ j = 1 := by simp [kro]
  have hrest : ∑ r : Fin (N - 1), ∑ j : Fin N, capTerm c j r x = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    dsimp [capTerm]; rw [← Finset.sum_mul]; simp [capDiff, kro, Finset.sum_sub_distrib]
  rw [hfirst, hrest, add_zero]

private lemma capacitancePotential_eventuallyEq_affine {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (j : Fin N) {x : ℝ} (hx : x ∈ (closure c.domain)ᶜ) :
    ∃ m q : ℝ, capacitancePotential hN c j =ᶠ[𝓝 x] fun y ↦ m * y + q := by
  rcases (mem_compl_closure_domain_iff hN c x).mp hx with hlt | hgt | ⟨r, hr⟩
  · refine ⟨0, kro ⟨0, hN⟩ j, ?_⟩
    filter_upwards [Iio_mem_nhds hlt] with y hy
    simpa only [zero_mul, zero_add] using capacitancePotential_of_le_leftEndpoint_zero hN c j hy.le
  · refine ⟨0, kro ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j, ?_⟩
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    simpa only [zero_mul, zero_add] using
      capacitancePotential_of_rightEndpoint_last_le hN c j hy.le
  · let slope : ℝ :=
      (kro ⟨(r : ℕ) + 1, by have := r.2; omega⟩ j - kro ⟨r, by have := r.2; omega⟩ j) /
        c.spacing ⟨r, by have := r.2; omega⟩
    let intercept : ℝ :=
      kro ⟨r, by have := r.2; omega⟩ j - slope * c.rightEndpoint ⟨r, by have := r.2; omega⟩
    refine ⟨slope, intercept, ?_⟩
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
    rw [capacitancePotential_of_mem_gap hN c j r ⟨hy.1.le, hy.2.le⟩]
    dsimp [slope, intercept, kro]
    have hs : c.spacing ⟨r, by have := r.2; omega⟩ ≠ 0 := (c.spacing_pos _).ne'
    field_simp [hs]; ring

/-- Smoothness of `capacitancePotential` on $\mathbb{R} \setminus \overline{\mathcal{D}}$. -/
theorem contDiffOn_capacitancePotential {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (j : Fin N) :
    ContDiffOn ℝ ⊤ (capacitancePotential hN c j) (closure c.domain)ᶜ := by
  intro x hx
  obtain ⟨m, q, heq⟩ := capacitancePotential_eventuallyEq_affine hN c j hx
  have haff : ContDiff ℝ ⊤ fun y ↦ m * y + q := by fun_prop
  exact (haff.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Exterior Sturm--Liouville formulation of `capacitancePotential`: on
$\mathbb{R} \setminus \overline{\mathcal{D}}$, the pair $(V_j, V_j')$ satisfies
`ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 0)`. -/
theorem isSturmLiouvilleSolOn_capacitancePotential {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (j : Fin N) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 0) (capacitancePotential hN c j)
      (deriv (capacitancePotential hN c j)) (closure c.domain)ᶜ := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro x hx
  obtain ⟨m, q, heq⟩ := capacitancePotential_eventuallyEq_affine hN c j hx
  have hd_aff : ∀ y : ℝ, HasDerivAt (fun z ↦ m * z + q) m y := fun y ↦ by
    simpa using ((hasDerivAt_id y).const_mul m).add_const q
  have hderiv_x : HasDerivAt (capacitancePotential hN c j) m x :=
    (hd_aff x).congr_of_eventuallyEq heq
  have hd1 : deriv (capacitancePotential hN c j) =ᶠ[𝓝 x] fun _ ↦ m :=
    heq.deriv.trans (Eventually.of_forall fun y ↦ (hd_aff y).deriv)
  have hderiv2_x : HasDerivAt (deriv (capacitancePotential hN c j)) 0 x :=
    (hasDerivAt_const x m).congr_of_eventuallyEq hd1
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [div_one, hderiv_x.deriv]
    exact hderiv_x.hasDerivWithinAt
  · simpa only [zero_mul, neg_zero] using hderiv2_x.hasDerivWithinAt

/-- The piecewise-affine function `capacitancePotential hN c j` satisfies
`IsCapacitancePotential c j`. -/
theorem isCapacitancePotential_capacitancePotential {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (j : Fin N) : IsCapacitancePotential c j (capacitancePotential hN c j) := by
  rw [isCapacitancePotential_def]
  refine ⟨by unfold capacitancePotential; fun_prop,
    (contDiffOn_capacitancePotential hN c j).of_le (by simp), ?_, ?_, ?_⟩
  · intro i x hx
    rw [c.resonatorInterval_def] at hx
    exact capacitancePotential_of_mem_Icc hN c i j ⟨hx.1.le, hx.2.le⟩
  · intro x hx
    have hderiv := (isSturmLiouvilleSolOn_capacitancePotential hN c j).hasDerivWithinAt_right hx
    simpa only [zero_mul, neg_zero] using
      (hderiv.hasDerivAt (isClosed_closure.isOpen_compl.mem_nhds hx)).deriv
  · refine Metric.isBounded_Icc (0 : ℝ) 1 |>.subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx_cl : x ∈ closure c.domain
    · rw [closure_domain_eq, mem_iUnion] at hx_cl
      rcases hx_cl with ⟨i, hxi⟩
      rw [capacitancePotential_of_mem_Icc hN c i j hxi]
      split_ifs <;> constructor <;> norm_num
    · rcases (mem_compl_closure_domain_iff hN c x).mp hx_cl with hlt | hgt | ⟨r, hr⟩
      · rw [capacitancePotential_of_le_leftEndpoint_zero hN c j hlt.le]
        split_ifs <;> constructor <;> norm_num
      · rw [capacitancePotential_of_rightEndpoint_last_le hN c j hgt.le]
        split_ifs <;> constructor <;> norm_num
      · rw [capacitancePotential_of_mem_gap hN c j r ⟨hr.1.le, hr.2.le⟩]
        set t := (x - c.rightEndpoint ⟨r, by have := r.2; omega⟩) /
          c.spacing ⟨r, by have := r.2; omega⟩
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.1.le) (c.spacing_pos _).le
        have ht1 : t ≤ 1 := (div_le_iff₀ (c.spacing_pos _)).mpr (by
          have := c.leftEndpoint_succ_eq r (by have := r.2; omega); linarith [hr.2])
        split_ifs <;> constructor <;> linarith

private lemma eq_affine_on_convex_open {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hddf : ∀ x ∈ U, deriv (deriv f) x = 0) :
    ∃ m q : ℝ, ∀ x ∈ U, f x = m * x + q := by
  have hdf_diff : DifferentiableOn ℝ (deriv f) U := fun x hx ↦
    ((hf.contDiffAt (hU_open.mem_nhds hx)).differentiableAt_deriv_two).differentiableWithinAt
  have hdf_const : ∀ x ∈ U, deriv f x = deriv f x₀ := by
    intro x hx
    refine hU_conv.is_const_of_fderivWithin_eq_zero hdf_diff (fun y hy ↦ ?_) hx hx₀
    rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hy)
      (hf.contDiffAt (hU_open.mem_nhds hy)).differentiableAt_deriv_two]
    ext1; simp [hddf y hy]
  let m := deriv f x₀
  have hg_diff : DifferentiableOn ℝ (fun x ↦ f x - m * x) U := fun x hx ↦
    (((hf.contDiffAt (hU_open.mem_nhds hx)).differentiableAt (by norm_num)).sub
      ((differentiableAt_id).const_mul m)).differentiableWithinAt
  have hg_const : ∀ x ∈ U, f x - m * x = f x₀ - m * x₀ := by
    intro x hx
    refine hU_conv.is_const_of_fderivWithin_eq_zero hg_diff (fun y hy ↦ ?_) hx hx₀
    have h1 : HasDerivAt f (deriv f y) y :=
      ((hf.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by norm_num)).hasDerivAt
    have h2 : HasDerivAt (fun z ↦ m * z) m y := by
      simpa using (hasDerivAt_id y).const_mul m
    have hd : HasDerivAt (fun z ↦ f z - m * z) (deriv f y - m) y := h1.sub h2
    rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hy) hd.differentiableAt]
    ext1; simp [hd.deriv, hdf_const y hy, m]
  exact ⟨m, f x₀ - m * x₀, fun x hx ↦ by linarith [hg_const x hx]⟩

private lemma slope_zero_of_affine_ray_bounded {x₀ d m q B : ℝ} (hd : d ≠ 0)
    (hb : ∀ t : ℝ, 0 < t → |m * (x₀ + t * d) + q| ≤ B) : m = 0 := by
  by_contra hm_ne
  have hmd_pos : 0 < |m * d| := abs_pos.mpr (mul_ne_zero hm_ne hd)
  have h2B : 0 < 2 * |B| + 1 := by linarith [abs_nonneg B]
  let t₁ : ℝ := 1
  let t₂ : ℝ := 1 + (2 * |B| + 1) / |m * d|
  have hb₁ := hb t₁ zero_lt_one
  have hb₂ := hb t₂ (by dsimp [t₂]; positivity)
  have hdiff : |(m * (x₀ + t₂ * d) + q) - (m * (x₀ + t₁ * d) + q)| = 2 * |B| + 1 := by
    have hlin : (m * (x₀ + t₂ * d) + q) - (m * (x₀ + t₁ * d) + q) =
        (m * d) * ((2 * |B| + 1) / |m * d|) := by dsimp [t₁, t₂]; ring
    rw [hlin, abs_mul, abs_div, abs_abs, abs_of_pos h2B, mul_div_cancel₀ _ hmd_pos.ne']
  have htri : |(m * (x₀ + t₂ * d) + q) - (m * (x₀ + t₁ * d) + q)| ≤ 2 * |B| := by
    calc |(m * (x₀ + t₂ * d) + q) - (m * (x₀ + t₁ * d) + q)|
        ≤ |m * (x₀ + t₂ * d) + q| + |m * (x₀ + t₁ * d) + q| := abs_sub _ _
      _ ≤ B + B := add_le_add hb₂ hb₁
      _ ≤ |B| + |B| := add_le_add (le_abs_self B) (le_abs_self B)
      _ = 2 * |B| := by ring
  linarith

/-- Uniqueness of the capacitance potential $V_j$: any function satisfying
`IsCapacitancePotential c j Vj` equals `capacitancePotential hN c j`. -/
theorem eq_capacitancePotential_of_isCapacitancePotential {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) (j : Fin N) {Vj : ℝ → ℝ} (hV : IsCapacitancePotential c j Vj) :
    Vj = capacitancePotential hN c j := by
  rcases (isCapacitancePotential_def c j Vj).mp hV with ⟨hcont, hreg, hres, hharm, hbnd⟩
  obtain ⟨B, hB⟩ := hbnd.exists_norm_le
  have hIcc : ∀ i : Fin N, ∀ x ∈ Icc (c.leftEndpoint i) (c.rightEndpoint i),
      Vj x = if i = j then 1 else 0 := by
    intro i x hx
    have hcl : x ∈ closure (c.resonatorInterval i) := by
      rwa [c.resonatorInterval_def, closure_Ioo (c.leftEndpoint_lt_rightEndpoint i).ne]
    exact closure_minimal (fun y hy ↦ hres i y hy) (isClosed_eq hcont continuous_const) hcl
  ext x
  by_cases hx_cl : x ∈ closure c.domain
  · rw [closure_domain_eq, mem_iUnion] at hx_cl
    rcases hx_cl with ⟨i, hxi⟩
    rw [hIcc i x hxi, capacitancePotential_of_mem_Icc hN c i j hxi]
  · rcases (mem_compl_closure_domain_iff hN c x).mp hx_cl with hlt | hgt | ⟨r, hr⟩
    · set a0 := c.leftEndpoint ⟨0, hN⟩
      have hsub : Iio a0 ⊆ (closure c.domain)ᶜ := fun y hy ↦
        (mem_compl_closure_domain_iff hN c y).mpr (Or.inl hy)
      obtain ⟨m, q, hmq⟩ := eq_affine_on_convex_open isOpen_Iio (convex_Iio a0)
        (show a0 - 1 ∈ Iio a0 by simp) (hreg.mono hsub) (fun y hy ↦ hharm y (hsub hy))
      have hm0 : m = 0 := slope_zero_of_affine_ray_bounded (d := -1) (by norm_num) fun t ht ↦ by
        have hy : a0 + t * (-1) ∈ Iio a0 := by simp [ht]
        rw [← hmq _ hy]; simpa [Real.norm_eq_abs] using hB (Vj _) ⟨_, rfl⟩
      have hqa : Vj a0 = q := by
        have hcl : a0 ∈ closure (Iio a0) := by rw [closure_Iio]; exact mem_Iic.mpr le_rfl
        exact closure_minimal (fun y hy ↦ by simp [hmq y hy, hm0])
          (isClosed_eq hcont continuous_const) hcl
      rw [hmq x hlt, hm0, zero_mul, zero_add, ← hqa,
        hIcc ⟨0, hN⟩ a0 (left_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint _).le),
        capacitancePotential_of_le_leftEndpoint_zero hN c j hlt.le]
    · set blast := c.rightEndpoint ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      have hsub : Ioi blast ⊆ (closure c.domain)ᶜ := fun y hy ↦
        (mem_compl_closure_domain_iff hN c y).mpr (Or.inr (Or.inl hy))
      obtain ⟨m, q, hmq⟩ := eq_affine_on_convex_open isOpen_Ioi (convex_Ioi blast)
        (show blast + 1 ∈ Ioi blast by simp) (hreg.mono hsub) (fun y hy ↦ hharm y (hsub hy))
      have hm0 : m = 0 := slope_zero_of_affine_ray_bounded (d := 1) one_ne_zero fun t ht ↦ by
        have hy : blast + t * 1 ∈ Ioi blast := by simp [ht]
        rw [← hmq _ hy]; simpa [Real.norm_eq_abs] using hB (Vj _) ⟨_, rfl⟩
      have hqb : Vj blast = q := by
        have hcl : blast ∈ closure (Ioi blast) := by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
        exact closure_minimal (fun y hy ↦ by simp [hmq y hy, hm0])
          (isClosed_eq hcont continuous_const) hcl
      rw [hmq x hgt, hm0, zero_mul, zero_add, ← hqb,
        hIcc ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ blast
          (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint _).le),
        capacitancePotential_of_rightEndpoint_last_le hN c j hgt.le]
    · set br := c.rightEndpoint ⟨r, by have := r.2; omega⟩
      set ar1 := c.leftEndpoint ⟨(r : ℕ) + 1, by have := r.2; omega⟩
      have hsub : Ioo br ar1 ⊆ (closure c.domain)ᶜ := fun y hy ↦
        (mem_compl_closure_domain_iff hN c y).mpr (Or.inr (Or.inr ⟨r, hy⟩))
      obtain ⟨m, q, hmq⟩ := eq_affine_on_convex_open isOpen_Ioo (convex_Ioo br ar1) hr
        (hreg.mono hsub) (fun y hy ↦ hharm y (hsub hy))
      have hlt_gap : br < ar1 := hr.1.trans hr.2
      have hIcc_gap : ∀ y ∈ Icc br ar1, Vj y = m * y + q := fun y hy ↦ by
        have hcl : y ∈ closure (Ioo br ar1) := by rwa [closure_Ioo hlt_gap.ne]
        exact closure_minimal (fun z hz ↦ hmq z hz) (isClosed_eq hcont (by fun_prop)) hcl
      have hleft_eq : Vj br = m * br + q := hIcc_gap br (left_mem_Icc.mpr hlt_gap.le)
      have hright_eq : Vj ar1 = m * ar1 + q := hIcc_gap ar1 (right_mem_Icc.mpr hlt_gap.le)
      have hbr_val : Vj br = if (⟨r, by have := r.2; omega⟩ : Fin N) = j then 1 else 0 :=
        hIcc ⟨r, by have := r.2; omega⟩ br
          (right_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint _).le)
      have har1_val : Vj ar1 =
          if (⟨(r : ℕ) + 1, by have := r.2; omega⟩ : Fin N) = j then 1 else 0 :=
        hIcc ⟨(r : ℕ) + 1, by have := r.2; omega⟩ ar1
          (left_mem_Icc.mpr (c.leftEndpoint_lt_rightEndpoint _).le)
      have hsp : ar1 - br = c.spacing ⟨r, by have := r.2; omega⟩ := by
        dsimp [ar1, br]; rw [c.leftEndpoint_succ_eq r (by have := r.2; omega)]; ring
      have hsub_ne : ar1 - br ≠ 0 := by rw [hsp]; exact (c.spacing_pos _).ne'
      rw [hmq x hr, capacitancePotential_of_mem_gap hN c j r ⟨hr.1.le, hr.2.le⟩,
        ← hbr_val, ← har1_val, hleft_eq, hright_eq]
      change m * x + q =
        (1 - (x - br) / c.spacing ⟨r, by have := r.2; omega⟩) * (m * br + q) +
        (x - br) / c.spacing ⟨r, by have := r.2; omega⟩ * (m * ar1 + q)
      rw [← hsp]; field_simp [hsub_ne]; ring


end Papers.arxiv_2507_02096
