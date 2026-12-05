module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_05861.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences
import Papers.arxiv_2504_05861.KyFanTriangulation
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Borsuk–Ulam, Discrete Stone–Tukey Ham Sandwich, and Polynomial Partitioning

This module establishes the topological and algebraic polynomial-partitioning theorems of
Section 2.3 of `arXiv:2504.05861`:

* `exists_zero_of_continuous_odd`: the Borsuk–Ulam theorem on the `ℓ_∞` sphere `lInfSphere n`.
* `exists_poly_bisect`: the discrete Stone–Tukey polynomial ham-sandwich theorem.
* `thm_GK15` (`main.tex:376`, Theorem 2.1): Guth–Katz polynomial partitioning in `ℝ^D`.
* `thm_Fox17` (`main.tex:383`, Theorem 2.2): Fox et al. polynomial partitioning on a
  `d`-dimensional irreducible real algebraic variety `V ⊆ ℝ^D`.
-/

public section

namespace Papers.arxiv_2504_05861

open scoped BigOperators

/-! ### 3. Borsuk–Ulam Theorem and Discrete Polynomial Ham Sandwich -/

section BorsukUlamAndHamSandwich

/-- The `ℓ_∞` unit sphere in `Fin (n + 1) → ℝ`: points with `∀ i, |x i| ≤ 1` and
`∃ i, |x i| = 1`. -/
@[expose] def lInfSphere (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ i, |x i| ≤ 1) ∧ ∃ i, |x i| = 1}

private lemma isCompact_lInfSphere (n : ℕ) : IsCompact (lInfSphere n) := by
  have hbox : IsCompact {x : Fin (n + 1) → ℝ | ∀ i, |x i| ≤ 1} := by
    have heq : {x : Fin (n + 1) → ℝ | ∀ i, |x i| ≤ 1} =
        Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (-1 : ℝ) 1 := by
      ext x; simp [abs_le, Pi.le_def, forall_and]
    rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {x : Fin (n + 1) → ℝ | ∃ i, |x i| = 1} := by
    have heq : {x : Fin (n + 1) → ℝ | ∃ i, |x i| = 1} =
        ⋃ i : Fin (n + 1), (fun x : Fin (n + 1) → ℝ ↦ |x i|) ⁻¹' {1} := by
      ext x; simp
    rw [heq]
    exact isClosed_iUnion_of_finite fun i ↦
      isClosed_singleton.preimage (continuous_abs.comp (continuous_apply i))
  exact hbox.inter_right hclosed

/-- **Borsuk–Ulam Theorem** on the `ℓ_∞` sphere `lInfSphere n ⊂ ℝ^{n+1}`: every continuous odd map
`f : (Fin (n + 1) → ℝ) → (Fin n → ℝ)` has a zero on `lInfSphere n`. -/
theorem exists_zero_of_continuous_odd {n : ℕ}
    (f : (Fin (n + 1) → ℝ) → (Fin n → ℝ))
    (hf : Continuous f) (hodd : ∀ x, f (-x) = -f x) :
    ∃ x ∈ lInfSphere n, f x = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ 1, ⟨fun _ ↦ by norm_num, 0, by norm_num⟩, funext fun i ↦ i.elim0⟩
  · by_contra hno
    push Not at hno
    -- For each `N ≥ 1`, rescale `[0, 2N]^{n+1}` to `[-1, 1]^{n+1}` and apply Tucker's lemma!
    have hstep : ∀ N : ℕ, 1 ≤ N →
        ∃ (u v : Fin (n + 1) → ℝ) (i : Fin n),
          u ∈ lInfSphere n ∧ v ∈ lInfSphere n ∧
          (∀ a, |u a - v a| ≤ 1 / (N : ℝ)) ∧
          (∀ j : Fin n, |f u j| ≤ |f u i|) ∧
          (∀ j : Fin n, |f v j| ≤ |f v i|) ∧
          f u i * f v i ≤ 0 := by
      intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      let toReal : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℝ) :=
        fun p a ↦ ((p a : ℝ) - (N : ℝ)) / (N : ℝ)
      have htoReal_neg : ∀ p, (∀ a, p a ≤ 2 * N) → toReal (gridNeg N p) = -toReal p := by
        intro p hp; ext a
        dsimp only [toReal, Pi.neg_apply]
        rw [gridNeg_coord]
        have hcast : ((2 * N - p a : ℕ) : ℝ) = 2 * (N : ℝ) - (p a : ℝ) := by
          rw [Nat.cast_sub (hp a), Nat.cast_mul, Nat.cast_ofNat]
        rw [hcast]; ring
      have htoReal_sph : ∀ p, (∀ a, p a ≤ 2 * N) → (∃ a, p a = 0 ∨ p a = 2 * N) →
          toReal p ∈ lInfSphere n := by
        intro p hp ⟨a₀, ha₀⟩
        refine ⟨fun a ↦ ?_, a₀, ?_⟩
        · dsimp only [toReal]
          rw [abs_div, abs_of_pos hNpos, div_le_one hNpos, abs_le]
          have h1 : (p a : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hp a
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (p a)]
        · dsimp only [toReal]
          rcases ha₀ with h0 | h2
          · rw [h0, Nat.cast_zero, zero_sub, neg_div, abs_neg, div_self hNpos.ne', abs_one]
          · rw [h2, Nat.cast_mul, Nat.cast_ofNat,
              show 2 * (N : ℝ) - (N : ℝ) = (N : ℝ) by ring, div_self hNpos.ne', abs_one]
      -- Canonical maximizing coordinate of `|f x ·|` (minimum index on ties: even in `x`!).
      let maxVal (x : Fin (n + 1) → ℝ) : ℝ :=
        (Finset.univ.image fun j : Fin n ↦ |f x j|).max' (Finset.image_nonempty.mpr
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
      have hmax_ge : ∀ x (j : Fin n), |f x j| ≤ maxVal x := fun x j ↦
        Finset.le_max' (Finset.univ.image fun j : Fin n ↦ |f x j|) |f x j|
          (Finset.mem_image_of_mem (fun j : Fin n ↦ |f x j|) (Finset.mem_univ j))
      have hmax_ex : ∀ x, (Finset.univ.filter fun j : Fin n ↦ |f x j| = maxVal x).Nonempty := by
        intro x
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
          (Finset.max'_mem (Finset.univ.image fun j : Fin n ↦ |f x j|)
            (Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩))
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let maxIdx (x : Fin (n + 1) → ℝ) : Fin n :=
        (Finset.univ.filter fun j : Fin n ↦ |f x j| = maxVal x).min' (hmax_ex x)
      have hmaxIdx_eq : ∀ x, |f x (maxIdx x)| = maxVal x := fun x ↦
        (Finset.mem_filter.mp (Finset.min'_mem _ (hmax_ex x))).2
      have hmaxIdx_even : ∀ x, maxIdx (-x) = maxIdx x := by
        intro x
        have hval : maxVal (-x) = maxVal x := by
          dsimp only [maxVal]
          congr 1; ext r; simp [hodd x]
        have hfilt : (Finset.univ.filter fun j : Fin n ↦ |f (-x) j| = maxVal (-x)) =
            (Finset.univ.filter fun j : Fin n ↦ |f x j| = maxVal x) := by
          ext j; simp [hodd x, hval]
        dsimp only [maxIdx]; simp_rw [hfilt]
      let lam : (Fin (n + 1) → ℕ) → ℤ := fun p ↦
        let x := toReal p
        let i := maxIdx x
        if 0 < f x i then ((i.1 + 1 : ℕ) : ℤ) else -((i.1 + 1 : ℕ) : ℤ)
      have hrange : ∀ p, (∀ a, p a ≤ 2 * N) → (∃ a, p a = 0 ∨ p a = 2 * N) →
          1 ≤ (lam p).natAbs ∧ (lam p).natAbs ≤ n := by
        intro p _ _
        dsimp only [lam]
        split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;>
          exact ⟨by omega, (maxIdx (toReal p)).2⟩
      have hant : ∀ p, (∀ a, p a ≤ 2 * N) → (∃ a, p a = 0 ∨ p a = 2 * N) →
          lam (gridNeg N p) = -lam p := by
        intro p hp hb
        have hsph := htoReal_sph p hp hb
        have hfx_ne : f (toReal p) (maxIdx (toReal p)) ≠ 0 := by
          intro h0
          apply hno (toReal p) hsph
          ext j
          have hle := hmax_ge (toReal p) j
          rw [← hmaxIdx_eq (toReal p), h0, abs_zero] at hle
          exact abs_nonpos_iff.mp hle
        dsimp only [lam]
        rw [htoReal_neg p hp, hmaxIdx_even (toReal p), hodd (toReal p), Pi.neg_apply]
        rcases lt_or_gt_of_ne hfx_ne with hlt | hgt
        · simp only [show 0 < -f (toReal p) (maxIdx (toReal p)) by linarith,
            show ¬ (0 < f (toReal p) (maxIdx (toReal p))) by linarith, ↓reduceIte, neg_neg]
        · simp only [show ¬ (0 < -f (toReal p) (maxIdx (toReal p))) by linarith, hgt, ↓reduceIte]
      obtain ⟨s, k₁, k₂, hcomp⟩ := exists_tucker_edge hN lam hrange hant
      let u := toReal (s.vertex k₁)
      let v := toReal (s.vertex k₂)
      have hi_eq : maxIdx u = maxIdx v := by
        have habs : (lam (s.vertex k₁)).natAbs = (lam (s.vertex k₂)).natAbs := by
          have : lam (s.vertex k₁) = -lam (s.vertex k₂) := by linarith
          rw [this, Int.natAbs_neg]
        dsimp only [lam, u, v] at habs ⊢
        split_ifs at habs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] at habs <;>
          exact Fin.ext (by omega)
      refine ⟨u, v, maxIdx u, htoReal_sph _ (s.vertex_le k₁) (s.vertex_on_bdry k₁),
        htoReal_sph _ (s.vertex_le k₂) (s.vertex_on_bdry k₂), fun a ↦ ?_,
        fun j ↦ (hmax_ge u j).trans_eq (hmaxIdx_eq u).symm,
        fun j ↦ (hmax_ge v j).trans_eq (hi_eq ▸ (hmaxIdx_eq v).symm), ?_⟩
      · dsimp only [u, v, toReal]
        rw [show ((s.vertex k₁ a : ℝ) - (N : ℝ)) / (N : ℝ) -
            ((s.vertex k₂ a : ℝ) - (N : ℝ)) / (N : ℝ) =
            ((s.vertex k₁ a : ℝ) - (s.vertex k₂ a : ℝ)) / (N : ℝ) by ring,
          abs_div, abs_of_pos hNpos]
        refine div_le_div_of_nonneg_right ?_ hNpos.le
        have h1 := s.vertex_lInf_le_one k₁ k₂ a
        have h2 : (((s.vertex k₁ a : ℤ) - (s.vertex k₂ a : ℤ) : ℤ) : ℝ) =
            (s.vertex k₁ a : ℝ) - (s.vertex k₂ a : ℝ) := by push_cast; ring
        rw [← h2, ← Int.cast_abs]; exact_mod_cast h1
      · dsimp only [lam] at hcomp
        change (if 0 < f u (maxIdx u) then ((maxIdx u).1 + 1 : ℤ) else -((maxIdx u).1 + 1 : ℤ)) +
          (if 0 < f v (maxIdx v) then ((maxIdx v).1 + 1 : ℤ) else -((maxIdx v).1 + 1 : ℤ)) = 0
          at hcomp
        rw [← hi_eq] at hcomp
        by_cases h1 : 0 < f u (maxIdx u) <;> by_cases h2 : 0 < f v (maxIdx u)
        · simp only [h1, h2, ↓reduceIte] at hcomp; omega
        · push Not at h2; exact mul_nonpos_of_nonneg_of_nonpos h1.le h2
        · push Not at h1; exact mul_nonpos_of_nonpos_of_nonneg h1 h2.le
        · simp only [h1, h2, ↓reduceIte] at hcomp; omega
    -- Extract a convergent subsequence from `u_N, v_N ∈ lInfSphere n` as `N → ∞`!
    choose uSeq vSeq iSeq hu_sph hv_sph huv_close hu_max hv_max hprod using
      fun k : ℕ ↦ hstep (k + 1) (Nat.succ_pos k)
    obtain ⟨x, hx_sph, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_lInfSphere n).tendsto_subseq hu_sph
    -- Some coordinate `i₀ : Fin n` occurs infinitely often in `iSeq ∘ φ`.
    have hinf_i : ∃ i₀ : Fin n, ∀ M : ℕ, ∃ k ≥ M, iSeq (φ k) = i₀ := by
      by_contra hnone; push Not at hnone
      choose Mf hMf using hnone
      let Mmax := (Finset.univ : Finset (Fin n)).sup Mf
      have hle : Mf (iSeq (φ Mmax)) ≤ Mmax :=
        Finset.le_sup (f := Mf) (Finset.mem_univ _)
      exact hMf (iSeq (φ Mmax)) Mmax hle rfl
    obtain ⟨i₀, hi₀⟩ := hinf_i
    -- Build a further subsequence `ψ` along which `iSeq (φ (ψ m)) = i₀`.
    let pickIdx : ℕ → ℕ :=
      Nat.rec (Classical.choose (hi₀ 0)) fun _ prev ↦ Classical.choose (hi₀ (prev + 1))
    have hpick_mono : StrictMono pickIdx := strictMono_nat_of_lt_succ fun m ↦ by
      have h1 := (Classical.choose_spec (hi₀ (pickIdx m + 1))).1
      change pickIdx m < Classical.choose (hi₀ (pickIdx m + 1))
      omega
    have hpick_eq : ∀ m, iSeq (φ (pickIdx m)) = i₀ := fun m ↦ by
      cases m with
      | zero => exact (Classical.choose_spec (hi₀ 0)).2
      | succ m => exact (Classical.choose_spec (hi₀ (pickIdx m + 1))).2
    let θ : ℕ → ℕ := φ ∘ pickIdx
    have hθ_mono : StrictMono θ := hφ_mono.comp hpick_mono
    have hu_lim : Filter.Tendsto (fun m ↦ uSeq (θ m)) Filter.atTop (nhds x) :=
      hφ_lim.comp hpick_mono.tendsto_atTop
    have hv_lim : Filter.Tendsto (fun m ↦ vSeq (θ m)) Filter.atTop (nhds x) := by
      rw [tendsto_pi_nhds]
      intro a
      have hua : Filter.Tendsto (fun m ↦ uSeq (θ m) a) Filter.atTop (nhds (x a)) :=
        (continuous_apply a).continuousAt.tendsto.comp hu_lim
      have hdiff0 : Filter.Tendsto (fun m ↦ vSeq (θ m) a - uSeq (θ m) a) Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm (fun m ↦ ?_)
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hθ_mono.tendsto_atTop)
        rw [Real.norm_eq_abs, abs_sub_comm]
        simpa using huv_close (θ m) a
      simpa using hua.add hdiff0
    have hfu_lim : Filter.Tendsto (fun m ↦ f (uSeq (θ m)) i₀) Filter.atTop (nhds (f x i₀)) :=
      ((continuous_apply i₀).comp hf).continuousAt.tendsto.comp hu_lim
    have hfv_lim : Filter.Tendsto (fun m ↦ f (vSeq (θ m)) i₀) Filter.atTop (nhds (f x i₀)) :=
      ((continuous_apply i₀).comp hf).continuousAt.tendsto.comp hv_lim
    have hprod_le : f x i₀ * f x i₀ ≤ 0 :=
      le_of_tendsto (hfu_lim.mul hfv_lim) (Filter.Eventually.of_forall fun m ↦ by
        rw [← hpick_eq m]; exact hprod (θ m))
    have hfxi0 : f x i₀ = 0 := by nlinarith
    apply hno x hx_sph
    ext j
    have hle : |f x j| ≤ |f x i₀| :=
      le_of_tendsto_of_tendsto
        (continuous_abs.continuousAt.tendsto.comp
          (((continuous_apply j).comp hf).continuousAt.tendsto.comp hu_lim))
        (continuous_abs.continuousAt.tendsto.comp hfu_lim)
        (Filter.Eventually.of_forall fun m ↦ by
          rw [← hpick_eq m]; exact hu_max (θ m) j)
    rw [hfxi0, abs_zero] at hle
    exact abs_nonpos_iff.mp hle

/-- **Discrete Stone–Tukey Polynomial Ham Sandwich Theorem**: given `D ≥ 1`, `s ≥ 1`, and `k`
finite subsets `S : Fin k → Finset (Fin m)` of indices of points `P : Fin m → (Fin D → ℝ)` with
`k < (s + 1) ^ D`, there exists a nonzero polynomial `f : MvPolynomial (Fin D) ℝ` of total degree
at most `D * s` that simultaneously bisects every `S j`: at most `|S j| / 2` points of `S j`
satisfy `eval (P i) f > 0` and at most `|S j| / 2` satisfy `eval (P i) f < 0`. -/
theorem exists_poly_bisect {D s k m : ℕ} (hk : k < (s + 1) ^ D)
    (P : Fin m → (Fin D → ℝ)) (S : Fin k → Finset (Fin m)) :
    ∃ f : MvPolynomial (Fin D) ℝ,
      f ≠ 0 ∧ f.totalDegree ≤ D * s ∧
      ∀ j : Fin k,
        ((S j).filter fun i ↦ 0 < MvPolynomial.eval (P i) f).card ≤ (S j).card / 2 ∧
        ((S j).filter fun i ↦ MvPolynomial.eval (P i) f < 0).card ≤ (S j).card / 2 := by
  classical
  -- Use the box of `(s + 1)^D` monomials `∏ r, X r ^ (α r)` with `α : Fin D → Fin (s + 1)`.
  let N := (s + 1) ^ D
  have hNpos : 0 < N := pow_pos (Nat.succ_pos s) D
  let eMon : Fin N ≃ (Fin D → Fin (s + 1)) :=
    (finCongr (by simp [N, Fintype.card_pi])).trans (Fintype.equivFin (Fin D → Fin (s + 1))).symm
  let monExp : Fin N → (Fin D →₀ ℕ) := fun t ↦
    Finsupp.equivFunOnFinite.symm (fun r ↦ (eMon t r).1)
  have hmon_inj : Function.Injective monExp := fun t₁ t₂ h ↦ by
    apply eMon.injective; ext r
    have := congrArg (fun f : Fin D →₀ ℕ ↦ f r) h
    simpa [monExp] using this
  have hmon_deg : ∀ t : Fin N, (monExp t).degree ≤ D * s := fun t ↦ by
    rw [Finsupp.degree_eq_sum]
    calc ∑ r : Fin D, (monExp t) r
        ≤ ∑ _r : Fin D, s := Finset.sum_le_sum fun r _ ↦ by
          dsimp [monExp]; exact Nat.lt_succ_iff.mp (eMon t r).2
      _ = D * s := by simp
  let polyOf (c : Fin N → ℝ) : MvPolynomial (Fin D) ℝ :=
    ∑ t : Fin N, MvPolynomial.monomial (monExp t) (c t)
  have hpoly_deg : ∀ c : Fin N → ℝ, (polyOf c).totalDegree ≤ D * s := fun c ↦
    (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun t _ ↦ (MvPolynomial.totalDegree_monomial_le _ _).trans (hmon_deg t))
  have hpoly_eval : ∀ (c : Fin N → ℝ) (x : Fin D → ℝ),
      MvPolynomial.eval x (polyOf c) = ∑ t : Fin N, c t * ∏ r : Fin D, (x r) ^ (eMon t r).1 := by
    intro c x
    simp only [polyOf, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  have hpoly_ne : ∀ c : Fin N → ℝ, c ≠ 0 → polyOf c ≠ 0 := by
    intro c hc h0
    apply hc; ext t
    have hcoeff := congrArg (fun p : MvPolynomial (Fin D) ℝ ↦ p.coeff (monExp t)) h0
    simp only [polyOf, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    rw [Finset.sum_eq_single t] at hcoeff
    · simpa using hcoeff
    · intro t' _ hne; simp [hmon_inj.ne hne]
    · intro h; exact (h (Finset.mem_univ t)).elim
  -- Pad `k` up to `N - 1` (`k ≤ N - 1`) and apply Borsuk–Ulam to the smooth sigmoid map!
  let n := N - 1
  have hnN : n + 1 = N := by omega
  let eN : Fin (n + 1) ≃ Fin N := finCongr hnN
  let sigmoid (ε t : ℝ) : ℝ := t / Real.sqrt (t ^ 2 + ε ^ 2)
  have hsig_odd : ∀ ε t, sigmoid ε (-t) = -sigmoid ε t := fun ε t ↦ by
    dsimp only [sigmoid]; rw [neg_sq, neg_div]
  have hsig_abs_le : ∀ {ε : ℝ} (_hε : 0 < ε) (t : ℝ), |sigmoid ε t| ≤ 1 := fun {ε} hε t ↦ by
    dsimp only [sigmoid]
    have hden : 0 < Real.sqrt (t ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_of_pos hden, div_le_one hden, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  -- For each `ℓ : ℕ`, let `ε_ℓ = 1 / (ℓ + 1)` and find `c_ℓ ∈ lInfSphere n` vanishing on `F_ℓ`.
  have hzeros : ∀ ℓ : ℕ, ∃ c ∈ lInfSphere n,
      ∀ j : Fin k,
        ∑ i ∈ S j, sigmoid (1 / ((ℓ : ℝ) + 1)) (MvPolynomial.eval (P i) (polyOf (c ∘ eN.symm))) =
          0 := by
    intro ℓ
    let ε : ℝ := 1 / ((ℓ : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let F : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun c j ↦
      if hj : j.1 < k then
        ∑ i ∈ S ⟨j.1, hj⟩, sigmoid ε (MvPolynomial.eval (P i) (polyOf (c ∘ eN.symm)))
      else 0
    have hFcont : Continuous F := by
      rw [continuous_pi_iff]
      intro j
      dsimp only [F]
      split_ifs with hj
      · refine continuous_finsetSum _ fun i _ ↦ ?_
        have hev_cont : Continuous fun c : Fin (n + 1) → ℝ ↦
            MvPolynomial.eval (P i) (polyOf (c ∘ eN.symm)) := by
          simp_rw [hpoly_eval]
          exact continuous_finsetSum _ fun t _ ↦
            (continuous_apply (eN.symm t)).mul continuous_const
        exact hev_cont.div
          (((hev_cont.pow 2).add continuous_const).sqrt)
          fun c ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
      · exact continuous_const
    have hFodd : ∀ c, F (-c) = -F c := by
      intro c; ext j
      dsimp only [F, Pi.neg_apply]
      split_ifs with hj
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hev_neg : MvPolynomial.eval (P i) (polyOf ((-c) ∘ eN.symm)) =
            -MvPolynomial.eval (P i) (polyOf (c ∘ eN.symm)) := by
          simp_rw [hpoly_eval, Function.comp_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        rw [hev_neg, hsig_odd]
      · simp
    obtain ⟨c, hc_sph, hc0⟩ := exists_zero_of_continuous_odd F hFcont hFodd
    refine ⟨c, hc_sph, fun j ↦ ?_⟩
    have hj_lt : j.1 < n := by omega
    have h1 := congrFun hc0 ⟨j.1, hj_lt⟩
    simpa [F, ε, j.2] using h1
  choose cSeq hc_sph hc_zero using hzeros
  obtain ⟨cLim, hcLim_sph, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_lInfSphere n).tendsto_subseq hc_sph
  let f : MvPolynomial (Fin D) ℝ := polyOf (cLim ∘ eN.symm)
  have hf_ne : f ≠ 0 := by
    apply hpoly_ne
    intro h0
    obtain ⟨a₀, ha₀⟩ := hcLim_sph.2
    have hval := congrFun h0 (eN a₀)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] at hval
    rw [hval, abs_zero] at ha₀; norm_num at ha₀
  refine ⟨f, hf_ne, hpoly_deg _, fun j ↦ ?_⟩
  let Apos := (S j).filter fun i ↦ 0 < MvPolynomial.eval (P i) f
  let Aneg := (S j).filter fun i ↦ MvPolynomial.eval (P i) f < 0
  have hev_lim : ∀ i : Fin m,
      Filter.Tendsto (fun r ↦ MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm)))
        Filter.atTop (nhds (MvPolynomial.eval (P i) f)) := by
    intro i
    dsimp only [f]
    simp_rw [hpoly_eval]
    refine tendsto_finsetSum _ fun t _ ↦ ?_
    exact ((continuous_apply (eN.symm t)).continuousAt.tendsto.comp hφ_lim).mul tendsto_const_nhds
  have hε_lim : Filter.Tendsto (fun r ↦ (1 : ℝ) / ((φ r : ℝ) + 1)) Filter.atTop (nhds 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
  have hsig_pos : ∀ i ∈ Apos,
      Filter.Tendsto (fun r ↦ sigmoid (1 / ((φ r : ℝ) + 1))
          (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm))))
        Filter.atTop (nhds 1) := by
    intro i hi
    have hpos : 0 < MvPolynomial.eval (P i) f := (Finset.mem_filter.mp hi).2
    have hden : Filter.Tendsto (fun r ↦
        Real.sqrt (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm)) ^ 2 +
          (1 / ((φ r : ℝ) + 1)) ^ 2))
        Filter.atTop (nhds (MvPolynomial.eval (P i) f)) := by
      have hsq := ((hev_lim i).pow 2).add (hε_lim.pow 2)
      rw [zero_pow two_ne_zero, add_zero] at hsq
      simpa [Real.sqrt_sq hpos.le] using hsq.sqrt
    have hdiv := (hev_lim i).div hden hpos.ne'
    rw [div_self hpos.ne'] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have hsig_neg : ∀ i ∈ Aneg,
      Filter.Tendsto (fun r ↦ sigmoid (1 / ((φ r : ℝ) + 1))
          (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm))))
        Filter.atTop (nhds (-1)) := by
    intro i hi
    have hneg : MvPolynomial.eval (P i) f < 0 := (Finset.mem_filter.mp hi).2
    have hden : Filter.Tendsto (fun r ↦
        Real.sqrt (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm)) ^ 2 +
          (1 / ((φ r : ℝ) + 1)) ^ 2))
        Filter.atTop (nhds (-MvPolynomial.eval (P i) f)) := by
      have hsq := ((hev_lim i).pow 2).add (hε_lim.pow 2)
      rw [zero_pow two_ne_zero, add_zero] at hsq
      have hsqrt : Real.sqrt (MvPolynomial.eval (P i) f ^ 2) = -MvPolynomial.eval (P i) f := by
        rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      simpa [hsqrt] using hsq.sqrt
    have hdiv := (hev_lim i).div hden (by linarith)
    rw [div_neg, div_self hneg.ne] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have hpos_le : Apos.card ≤ (S j).card - Apos.card := by
    have hR : (Apos.card : ℝ) ≤ (((S j \ Apos).card : ℕ) : ℝ) := by
      refine le_of_tendsto (tendsto_finsetSum Apos hsig_pos |>.trans (by simp)) ?_
      refine Filter.Eventually.of_forall fun r ↦ ?_
      have hsum0 := hc_zero (φ r) j
      have hpart : ∑ i ∈ Apos, sigmoid (1 / ((φ r : ℝ) + 1))
            (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm))) =
          -∑ i ∈ S j \ Apos, sigmoid (1 / ((φ r : ℝ) + 1))
            (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm))) := by
        have hadd := Finset.sum_sdiff (Finset.filter_subset _ (S j) : Apos ⊆ S j)
          (f := fun i ↦ sigmoid (1 / ((φ r : ℝ) + 1))
            (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm))))
        linarith
      rw [hpart, ← Finset.sum_neg_distrib]
      calc ∑ i ∈ S j \ Apos, -sigmoid (1 / ((φ r : ℝ) + 1))
              (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm)))
          ≤ ∑ _i ∈ S j \ Apos, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have habs := hsig_abs_le (ε := 1 / ((φ r : ℝ) + 1)) (by positivity)
              (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm)))
            linarith [(abs_le.mp habs).1]
        _ = ((S j \ Apos).card : ℝ) := by simp
    have hnat : Apos.card ≤ (S j \ Apos).card := by exact_mod_cast hR
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hnat
    exact hnat
  have hneg_le : Aneg.card ≤ (S j).card - Aneg.card := by
    have hR : (Aneg.card : ℝ) ≤ (((S j \ Aneg).card : ℕ) : ℝ) := by
      have hlim_neg : Filter.Tendsto (fun r ↦ -∑ i ∈ Aneg, sigmoid (1 / ((φ r : ℝ) + 1))
            (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm))))
          Filter.atTop (nhds (Aneg.card : ℝ)) := by
        have h1 := (tendsto_finsetSum Aneg hsig_neg).neg
        simpa using h1
      refine le_of_tendsto hlim_neg (Filter.Eventually.of_forall fun r ↦ ?_)
      have hsum0 := hc_zero (φ r) j
      have hpart : -∑ i ∈ Aneg, sigmoid (1 / ((φ r : ℝ) + 1))
            (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm))) =
          ∑ i ∈ S j \ Aneg, sigmoid (1 / ((φ r : ℝ) + 1))
            (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm))) := by
        have hadd := Finset.sum_sdiff (Finset.filter_subset _ (S j) : Aneg ⊆ S j)
          (f := fun i ↦ sigmoid (1 / ((φ r : ℝ) + 1))
            (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm))))
        linarith
      rw [hpart]
      calc ∑ i ∈ S j \ Aneg, sigmoid (1 / ((φ r : ℝ) + 1))
              (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm)))
          ≤ ∑ _i ∈ S j \ Aneg, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have habs := hsig_abs_le (ε := 1 / ((φ r : ℝ) + 1)) (by positivity)
              (MvPolynomial.eval (P i) (polyOf (cSeq (φ r) ∘ eN.symm)))
            linarith [(abs_le.mp habs).2]
        _ = ((S j \ Aneg).card : ℝ) := by simp
    have hnat : Aneg.card ≤ (S j \ Aneg).card := by exact_mod_cast hR
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hnat
    exact hnat
  change Apos.card ≤ (S j).card / 2 ∧ Aneg.card ≤ (S j).card / 2
  exact ⟨by omega, by omega⟩

end BorsukUlamAndHamSandwich

/-! ### 4. Theorem 2.1 (`thm:GK15`) and Theorem 2.2 (`thm:Fox17`) -/

section PolynomialPartitioning

/-- Zero set `Z(f) = {x ∈ ℝ^D | eval x f = 0}` of a multivariate polynomial `f`. -/
@[expose] def polyZeroSet {D : ℕ} (f : MvPolynomial (Fin D) ℝ) : Set (Fin D → ℝ) :=
  {x | MvPolynomial.eval x f = 0}

lemma mem_polyZeroSet_iff {D : ℕ} (f : MvPolynomial (Fin D) ℝ) (x : Fin D → ℝ) :
    x ∈ polyZeroSet f ↔ MvPolynomial.eval x f = 0 := Iff.rfl

/-- A nonzero polynomial in `ℝ[x_1, ..., x_D]` cannot vanish identically on a nonempty open set. -/
lemma exists_eval_ne_zero_of_isOpen {D : ℕ} {f : MvPolynomial (Fin D) ℝ} (hf : f ≠ 0)
    {U : Set (Fin D → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, MvPolynomial.eval x f ≠ 0 := by
  induction D with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    have hf_eq : f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
      ext m; simp [Subsingleton.elim m 0, MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
    rw [hf_eq, MvPolynomial.eval_C]
    intro h0; exact hf (by rw [hf_eq, h0, map_zero])
  | succ D ih =>
    obtain ⟨x₀, hx₀⟩ := hne
    rw [Metric.isOpen_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU x₀ hx₀
    -- Write `f` as a univariate polynomial in `X 0` over `MvPolynomial (Fin D) ℝ` via
    -- `finSuccEquiv`.
    let q : Polynomial (MvPolynomial (Fin D) ℝ) := MvPolynomial.finSuccEquiv ℝ D f
    have hq_ne : q ≠ 0 := fun h0 ↦ hf ((MvPolynomial.finSuccEquiv ℝ D).injective
      (by simpa [q] using h0))
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    let U' : Set (Fin D → ℝ) := Metric.ball (Fin.tail x₀) ε
    obtain ⟨y', hy', hlc_eval⟩ :=
      ih hlc_ne Metric.isOpen_ball ⟨Fin.tail x₀, Metric.mem_ball_self hε⟩
    -- Evaluate coefficients of `q` at `y'`: obtain a nonzero univariate polynomial in `ℝ[X]`.
    let p : Polynomial ℝ := q.map (MvPolynomial.eval y')
    have hp_ne : p ≠ 0 := by
      intro h0
      have := congrArg (fun g : Polynomial ℝ ↦ g.coeff q.natDegree) h0
      simp only [p, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at this
      exact hlc_eval this
    -- The open interval `(x₀ 0 - ε, x₀ 0 + ε)` is infinite, so `p` cannot vanish on all of it.
    have hinf : (Set.Ioo (x₀ 0 - ε) (x₀ 0 + ε)).Infinite := Set.Ioo_infinite (by linarith)
    have hfin : {t : ℝ | p.eval t = 0}.Finite := (Polynomial.roots p).toFinset.finite_toSet.subset
      fun t ht ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr ht)
    obtain ⟨t, ht_Ioo, ht_nz⟩ := (hinf.sdiff hfin).nonempty
    let x : Fin (D + 1) → ℝ := Fin.cons t y'
    have hx_ball : x ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      cases i using Fin.cases with
      | zero =>
        simp only [x, Fin.cons_zero, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
      | succ i =>
        have hyi := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hy') i
        simpa [x, Fin.tail] using hyi
    refine ⟨x, hball hx_ball, ?_⟩
    have hev : MvPolynomial.eval x f = p.eval t := by
      simpa [x, p, q] using MvPolynomial.eval_eq_eval_mv_eval' y' t f
    rw [hev]; exact ht_nz

/-- **Theorem 2.1** (`thm:GK15`, Guth and Katz 2015, Theorem 4.1, `main.tex:376-381`):
for every constant `D ≥ 1`, there exists `C > 0` such that for every finite point set
`P : Fin m → (Fin D → ℝ)` and every parameter `1 < k < m`, there exists a nonzero polynomial
`f : MvPolynomial (Fin D) ℝ` of degree `f.totalDegree ≤ C * k^{1 / D}` such that every connected
component of `ℝ^D \ Z(f)` contains at most `m / k` points of `P`. -/
theorem thm_GK15 (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m k : ℕ) (P : Fin m → (Fin D → ℝ)),
      1 < k → k < m →
      ∃ f : MvPolynomial (Fin D) ℝ,
        f ≠ 0 ∧
        (f.totalDegree : ℝ) ≤ C * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) ∧
        ∀ x ∈ (polyZeroSet f)ᶜ,
          ({i : Fin m | P i ∈ connectedComponentIn (polyZeroSet f)ᶜ x}).ncard ≤ m / k := by
  classical
  let α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ))
  have hα_gt1 : 1 < α := Real.one_lt_rpow (by norm_num) (by positivity)
  let C : ℝ := 2 * (D : ℝ) * α / (α - 1)
  have hC_pos : 0 < C := div_pos (by positivity) (by linarith)
  refine ⟨C, hC_pos, fun m k P hk1 _ ↦ ?_⟩
  -- Number of bisection rounds `L = Nat.clog 2 k`, so `k ≤ 2^L < 2 * k`.
  let L : ℕ := Nat.clog 2 k
  have hk_le : k ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) k
  have h2L_lt : 2 ^ L < 2 * k := by
    rcases Nat.eq_zero_or_pos L with hL0 | hLpos
    · rw [hL0] at hk_le; omega
    · have hprev : 2 ^ (L - 1) < k := by
        by_contra hge
        push Not at hge
        have hle : L ≤ L - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
        omega
      have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  -- Construct inductively for `t = 0, ..., L` a polynomial `F_t ≠ 0` and a family of `2^t` pieces
  -- partitioning `{i | eval (P i) F_t ≠ 0}` with each piece of size `≤ m / 2^t` and separated by
  -- `Z(F_t)`.
  have hstep : ∀ t : ℕ, ∃ (F : MvPolynomial (Fin D) ℝ) (parts : Fin (2 ^ t) → Finset (Fin m)),
      F ≠ 0 ∧
      (F.totalDegree : ℝ) ≤ ∑ r ∈ Finset.range t, (2 * (D : ℝ) * α ^ r) ∧
      (∀ c : Fin (2 ^ t), (parts c).card ≤ m / 2 ^ t) ∧
      (∀ i : Fin m, MvPolynomial.eval (P i) F ≠ 0 → ∃ c, i ∈ parts c) ∧
      (∀ (c₁ c₂ : Fin (2 ^ t)), ∀ i₁ ∈ parts c₁, ∀ i₂ ∈ parts c₂,
        c₁ ≠ c₂ → P i₂ ∉ connectedComponentIn (polyZeroSet F)ᶜ (P i₁)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨1, fun _ ↦ Finset.univ, one_ne_zero, by simp, fun _ ↦ by simp,
        fun i _ ↦ ⟨0, Finset.mem_univ i⟩, fun c₁ c₂ _ _ _ _ hne ↦
          absurd (Fin.ext (by have := c₁.2; have := c₂.2; omega)) hne⟩
    | succ t ih =>
      obtain ⟨F, parts, hF_ne, hF_deg, hcard, hcov, hsep⟩ := ih
      let s : ℕ := Nat.ceil (α ^ t)
      have hpow_gt : 2 ^ t < (s + 1) ^ D := by
        have h1 : α ^ t ≤ (s : ℝ) := Nat.le_ceil _
        have h2 : (α ^ t) ^ D < ((s : ℝ) + 1) ^ D :=
          pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
        have hαD_base : α ^ D = (2 : ℝ) := by
          dsimp only [α]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            one_div_mul_cancel (by positivity), Real.rpow_one]
        have hαD : (α ^ t) ^ D = ((2 ^ t : ℕ) : ℝ) := by
          rw [← pow_mul, mul_comm, pow_mul, hαD_base]
          norm_cast
        rw [hαD] at h2
        exact_mod_cast h2
      obtain ⟨g, hg_ne, hg_deg, hbisect⟩ := exists_poly_bisect hpow_gt P parts
      let F' := F * g
      have hF'_ne : F' ≠ 0 := mul_ne_zero hF_ne hg_ne
      let parts' : Fin (2 ^ (t + 1)) → Finset (Fin m) := fun idx ↦
        let c : Fin (2 ^ t) := ⟨idx.1 / 2, by
          have h1 : idx.1 < 2 ^ t * 2 := by simpa [pow_succ] using idx.2
          omega⟩
        if idx.1 % 2 = 0 then
          (parts c).filter fun i ↦ 0 < MvPolynomial.eval (P i) g
        else
          (parts c).filter fun i ↦ MvPolynomial.eval (P i) g < 0
      refine ⟨F', parts', hF'_ne, ?_, ?_, ?_, ?_⟩
      · have hs_le : (s : ℝ) ≤ 2 * α ^ t := by
          have h1 : (s : ℝ) < α ^ t + 1 := Nat.ceil_lt_add_one (by positivity)
          have h2 : (1 : ℝ) ≤ α ^ t := one_le_pow₀ hα_gt1.le
          linarith
        have hg_degR : (g.totalDegree : ℝ) ≤ 2 * (D : ℝ) * α ^ t := by
          calc (g.totalDegree : ℝ) ≤ ((D * s : ℕ) : ℝ) := by exact_mod_cast hg_deg
            _ = (D : ℝ) * (s : ℝ) := by push_cast; ring
            _ ≤ (D : ℝ) * (2 * α ^ t) := mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg D)
            _ = 2 * (D : ℝ) * α ^ t := by ring
        rw [Finset.sum_range_succ]
        calc (F'.totalDegree : ℝ) ≤ ((F.totalDegree + g.totalDegree : ℕ) : ℝ) := by
              exact_mod_cast MvPolynomial.totalDegree_mul F g
          _ = (F.totalDegree : ℝ) + (g.totalDegree : ℝ) := by push_cast; ring
          _ ≤ (∑ r ∈ Finset.range t, 2 * (D : ℝ) * α ^ r) + 2 * (D : ℝ) * α ^ t :=
              add_le_add hF_deg hg_degR
      · intro idx
        let c : Fin (2 ^ t) := ⟨idx.1 / 2, by
          have h1 : idx.1 < 2 ^ t * 2 := by simpa [pow_succ] using idx.2
          omega⟩
        have hhalf : (parts' idx).card ≤ (parts c).card / 2 := by
          dsimp only [parts']
          split_ifs
          · exact (hbisect c).1
          · exact (hbisect c).2
        calc (parts' idx).card ≤ (parts c).card / 2 := hhalf
          _ ≤ (m / 2 ^ t) / 2 := Nat.div_le_div_right (hcard c)
          _ = m / 2 ^ (t + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
      · intro i hi
        have hFi : MvPolynomial.eval (P i) F ≠ 0 := by
          intro h0; apply hi; simp [F', h0]
        have hgi : MvPolynomial.eval (P i) g ≠ 0 := by
          intro h0; apply hi; simp [F', h0]
        obtain ⟨c, hc⟩ := hcov i hFi
        rcases lt_or_gt_of_ne hgi with hlt | hgt
        · refine ⟨⟨2 * c.1 + 1, by have := c.2; rw [pow_succ]; omega⟩, ?_⟩
          dsimp only [parts']
          have hmod : ¬ (2 * c.1 + 1) % 2 = 0 := by omega
          have hdiv : (⟨(2 * c.1 + 1) / 2, by have := c.2; omega⟩ : Fin (2 ^ t)) =
              c := Fin.ext (by dsimp; omega)
          simp only [hmod, ↓reduceIte, hdiv]
          exact Finset.mem_filter.mpr ⟨hc, hlt⟩
        · refine ⟨⟨2 * c.1, by have := c.2; rw [pow_succ]; omega⟩, ?_⟩
          dsimp only [parts']
          have hmod : (2 * c.1) % 2 = 0 := by omega
          have hdiv : (⟨(2 * c.1) / 2, by have := c.2; omega⟩ : Fin (2 ^ t)) =
              c := Fin.ext (by dsimp; omega)
          simp only [hmod, ↓reduceIte, hdiv]
          exact Finset.mem_filter.mpr ⟨hc, hgt⟩
      · intro idx₁ idx₂ i₁ hi₁ i₂ hi₂ hne hconn
        let c₁ : Fin (2 ^ t) := ⟨idx₁.1 / 2, by
          have h1 : idx₁.1 < 2 ^ t * 2 := by simpa [pow_succ] using idx₁.2
          omega⟩
        let c₂ : Fin (2 ^ t) := ⟨idx₂.1 / 2, by
          have h1 : idx₂.1 < 2 ^ t * 2 := by simpa [pow_succ] using idx₂.2
          omega⟩
        have hmem1 : i₁ ∈ parts c₁ := by
          dsimp only [parts'] at hi₁; split_ifs at hi₁ <;> exact (Finset.mem_filter.mp hi₁).1
        have hmem2 : i₂ ∈ parts c₂ := by
          dsimp only [parts'] at hi₂; split_ifs at hi₂ <;> exact (Finset.mem_filter.mp hi₂).1
        by_cases hc : c₁ = c₂
        · -- Same parent piece `c₁ = c₂`, so opposite signs of `g`!
          have hmod_ne : idx₁.1 % 2 ≠ idx₂.1 % 2 := by
            intro hm
            have hdiv : idx₁.1 / 2 = idx₂.1 / 2 := congrArg Fin.val hc
            exact hne (Fin.ext (by omega))
          have hg_cont : Continuous (fun x : Fin D → ℝ ↦ MvPolynomial.eval x g) :=
            MvPolynomial.continuous_eval g
          have hpc : IsPreconnected (connectedComponentIn (polyZeroSet F')ᶜ (P i₁)) :=
            isPreconnected_connectedComponentIn
          have himg : IsPreconnected ((fun x ↦ MvPolynomial.eval x g) ''
              connectedComponentIn (polyZeroSet F')ᶜ (P i₁)) :=
            hpc.image _ hg_cont.continuousOn
          have hno0 : (0 : ℝ) ∉ (fun x ↦ MvPolynomial.eval x g) ''
              connectedComponentIn (polyZeroSet F')ᶜ (P i₁) := by
            rintro ⟨y, hy, hy0⟩
            have hyF' : y ∈ (polyZeroSet F')ᶜ := connectedComponentIn_subset _ _ hy
            apply hyF'; simp [polyZeroSet, F', hy0]
          have hmem_self : P i₁ ∈ connectedComponentIn (polyZeroSet F')ᶜ (P i₁) :=
            mem_connectedComponentIn (by
              have := connectedComponentIn_nonempty_iff.mp ⟨P i₂, hconn⟩
              exact this)
          have h1 : MvPolynomial.eval (P i₁) g ∈ (fun x ↦ MvPolynomial.eval x g) ''
              connectedComponentIn (polyZeroSet F')ᶜ (P i₁) := ⟨P i₁, hmem_self, rfl⟩
          have h2 : MvPolynomial.eval (P i₂) g ∈ (fun x ↦ MvPolynomial.eval x g) ''
              connectedComponentIn (polyZeroSet F')ᶜ (P i₁) := ⟨P i₂, hconn, rfl⟩
          have h0_between : (0 : ℝ) ∈ (fun x ↦ MvPolynomial.eval x g) ''
              connectedComponentIn (polyZeroSet F')ᶜ (P i₁) := by
            dsimp only [parts'] at hi₁ hi₂
            by_cases hm1 : idx₁.1 % 2 = 0
            · have hm2 : ¬ idx₂.1 % 2 = 0 := by omega
              simp only [hm1, ↓reduceIte] at hi₁; simp only [hm2, ↓reduceIte] at hi₂
              exact himg.Icc_subset h2 h1 ⟨(Finset.mem_filter.mp hi₂).2.le,
                (Finset.mem_filter.mp hi₁).2.le⟩
            · have hm2 : idx₂.1 % 2 = 0 := by omega
              simp only [hm1, ↓reduceIte] at hi₁; simp only [hm2, ↓reduceIte] at hi₂
              exact himg.Icc_subset h1 h2 ⟨(Finset.mem_filter.mp hi₁).2.le,
                (Finset.mem_filter.mp hi₂).2.le⟩
          exact hno0 h0_between
        · -- Different parent pieces `c₁ ≠ c₂`:
          -- `connectedComponentIn (Z(F'))ᶜ ⊆ connectedComponentIn (Z(F))ᶜ`!
          have hsub : (polyZeroSet F')ᶜ ⊆ (polyZeroSet F)ᶜ := by
            intro y hy hF0; apply hy
            simp only [polyZeroSet, Set.mem_ofPred_eq, F', map_mul, mul_eq_zero]
            exact Or.inl hF0
          exact hsep c₁ c₂ i₁ hmem1 i₂ hmem2 hc (connectedComponentIn_mono (P i₁) hsub hconn)
  obtain ⟨F, parts, hF_ne, hF_deg, hcard, hcov, hsep⟩ := hstep L
  refine ⟨F, hF_ne, ?_, ?_⟩
  · -- Sum geometric series `∑_{r < L} 2 D α^r ≤ C * k^{1/D}`!
    have hgeom : ∑ r ∈ Finset.range L, α ^ r = (α ^ L - 1) / (α - 1) := by
      have h1 := geom_sum_mul α L
      rw [eq_div_iff (by linarith : α - 1 ≠ 0)]
      exact h1
    have hαL_le : α ^ L ≤ α * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
      have h1 : ((2 ^ L : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2L_lt.le
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (D : ℝ))
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg k)] at h2
      have h3 : ((2 ^ L : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) = α ^ L := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rwa [h3] at h2
    calc (F.totalDegree : ℝ)
        ≤ ∑ r ∈ Finset.range L, 2 * (D : ℝ) * α ^ r := hF_deg
      _ = 2 * (D : ℝ) * ∑ r ∈ Finset.range L, α ^ r := by rw [Finset.mul_sum]
      _ = 2 * (D : ℝ) * ((α ^ L - 1) / (α - 1)) := by rw [hgeom]
      _ ≤ 2 * (D : ℝ) * (α ^ L / (α - 1)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith))
            (by positivity)
      _ ≤ 2 * (D : ℝ) * (α * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) / (α - 1)) := by
          refine mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hαL_le (by linarith)) (by positivity)
      _ = C * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by dsimp only [C]; ring
  · intro x hx
    let Sx : Set (Fin m) := {i : Fin m | P i ∈ connectedComponentIn (polyZeroSet F)ᶜ x}
    rcases Sx.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
    · simp [Sx, hemp]
    · have hPi0 : MvPolynomial.eval (P i₀) F ≠ 0 := connectedComponentIn_subset _ _ hi₀
      obtain ⟨c₀, hc₀⟩ := hcov i₀ hPi0
      have hsub : Sx ⊆ (parts c₀ : Set (Fin m)) := by
        intro i hi
        have hPi : MvPolynomial.eval (P i) F ≠ 0 := connectedComponentIn_subset _ _ hi
        obtain ⟨c, hc⟩ := hcov i hPi
        by_cases hceq : c = c₀
        · exact hceq ▸ hc
        · exfalso
          have heq_comp : connectedComponentIn (polyZeroSet F)ᶜ x =
              connectedComponentIn (polyZeroSet F)ᶜ (P i₀) :=
            connectedComponentIn_eq hi₀
          dsimp only [Sx] at hi
          rw [heq_comp] at hi
          exact hsep c₀ c i₀ hc₀ i hc (Ne.symm hceq) hi
      calc Sx.ncard ≤ (parts c₀ : Set (Fin m)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = (parts c₀).card := Set.ncard_coe_finset _
        _ ≤ m / 2 ^ L := hcard c₀
        _ ≤ m / k := Nat.div_le_div_left hk_le (by omega)


/-- **Theorem 2.2** (`thm:Fox17`, Fox et al. 2017, Theorem 4.3, `main.tex:383-387`):
for every constants `1 ≤ d ≤ D`, there exists `C > 0` such that for every `d`-dimensional
irreducible real algebraic variety `V ⊆ ℝ^D` (with prime vanishing ideal
`MvPolynomial.vanishingIdeal V` and Krull dimension
`ringKrullDim (MvPolynomial (Fin D) ℝ ⧸ MvPolynomial.vanishingIdeal V) = d`), every `m` points
`P : Fin m → (Fin D → ℝ)` in `V`, and every `1 < k < m`, there exists `f : MvPolynomial (Fin D) ℝ`
of degree `≤ C * k^{1 / d}` such that `f ∉ MvPolynomial.vanishingIdeal V` and every connected
component of `ℝ^D \ Z(f)` contains at most `m / k` points of `P`. -/
theorem thm_Fox17 (d D : ℕ) (hd : 1 ≤ d) (_hdD : d ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Set (Fin D → ℝ)),
      (MvPolynomial.vanishingIdeal ℝ V).IsPrime →
      ringKrullDim (MvPolynomial (Fin D) ℝ ⧸ MvPolynomial.vanishingIdeal ℝ V) = (d : WithBot ℕ∞) →
      ∀ (m k : ℕ) (P : Fin m → (Fin D → ℝ)),
        (∀ i, P i ∈ V) → 1 < k → k < m →
        ∃ f : MvPolynomial (Fin D) ℝ,
          f ∉ MvPolynomial.vanishingIdeal ℝ V ∧
          (f.totalDegree : ℝ) ≤ C * (k : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ∧
          ∀ x ∈ (polyZeroSet f)ᶜ,
            ({i : Fin m | P i ∈ connectedComponentIn (polyZeroSet f)ᶜ x}).ncard ≤ m / k := by
  classical
  obtain ⟨C, hC, hGK⟩ := thm_GK15 d hd
  refine ⟨C, hC, fun V hprime hdim m k P _ hk1 hkm ↦ ?_⟩
  let I : Ideal (MvPolynomial (Fin D) ℝ) := MvPolynomial.vanishingIdeal ℝ V
  have : I.IsPrime := hprime
  let A := MvPolynomial (Fin D) ℝ ⧸ I
  let mk : MvPolynomial (Fin D) ℝ →ₐ[ℝ] A := Ideal.Quotient.mkₐ ℝ I
  let x : Fin D → A := fun r ↦ mk (MvPolynomial.X r)
  have hadj_top : Algebra.adjoin ℝ (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    intro a ha; clear ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change mk p ∈ Algebra.adjoin ℝ (Set.range x)
    induction p using MvPolynomial.induction_on with
    | C c =>
      have : mk (MvPolynomial.C c) = algebraMap ℝ A c := rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p r hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨r, rfl⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range x)) A := by
    refine ⟨fun a ↦ ?_⟩
    have ha : a ∈ Algebra.adjoin ℝ (Set.range x) := hadj_top ▸ trivial
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin ℝ (Set.range x))
  obtain ⟨t, ht_sub, ht_tb⟩ := exists_isTranscendenceBasis_subset (R := ℝ) (Set.range x)
  have htrdeg_eq : (Algebra.trdeg ℝ A).toNat = d := by
    have hkr := TauCeti.ringKrullDim_eq_toNat_trdeg (k := ℝ) A
    rw [hdim] at hkr
    exact_mod_cast hkr.symm
  have ht_fin : t.Finite := (Set.finite_range x).subset ht_sub
  have ht_card : ht_fin.toFinset.card = d := by
    have hcard_c : Cardinal.mk t = Algebra.trdeg ℝ A := ht_tb.cardinalMk_eq_trdeg
    have hfin_c : Cardinal.mk t = (ht_fin.toFinset.card : Cardinal) := by
      have heq : t ≃ ht_fin.toFinset :=
        { toFun := fun z ↦ ⟨z.1, ht_fin.mem_toFinset.mpr z.2⟩
          invFun := fun z ↦ ⟨z.1, ht_fin.mem_toFinset.mp z.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Cardinal.mk_congr heq).trans (by rw [Cardinal.mk_fintype, Fintype.card_coe])
    have hto : (Algebra.trdeg ℝ A).toNat = ht_fin.toFinset.card := by
      rw [← hcard_c, hfin_c, Cardinal.toNat_natCast]
    omega
  let e : Fin d ≃ ht_fin.toFinset := (ht_fin.toFinset.equivFin.trans (finCongr ht_card)).symm
  have hchoose : ∀ j : Fin d, ∃ r : Fin D, x r = (e j).1 := fun j ↦
    ht_sub (ht_fin.mem_toFinset.mp (e j).2)
  choose ι hι using hchoose
  have hι_indep : AlgebraicIndependent ℝ (x ∘ ι) := by
    have heq : x ∘ ι = (fun z : t ↦ (z : A)) ∘
        (fun j : Fin d ↦ ⟨(e j).1, ht_fin.mem_toFinset.mp (e j).2⟩) := by
      ext j; exact hι j
    rw [heq]
    refine ht_tb.1.comp _ fun j₁ j₂ h ↦ e.injective (Subtype.ext ?_)
    exact congrArg (Subtype.val : t → A) h
  let π : (Fin D → ℝ) → (Fin d → ℝ) := fun y ↦ y ∘ ι
  have hπ_cont : Continuous π := continuous_pi fun r ↦ continuous_apply (ι r)
  obtain ⟨g, hg_ne, hg_deg, hg_comp⟩ := hGK m k (fun i ↦ π (P i)) hk1 hkm
  let f : MvPolynomial (Fin D) ℝ := MvPolynomial.rename ι g
  have hf_eval : ∀ y : Fin D → ℝ, MvPolynomial.eval y f = MvPolynomial.eval (π y) g := fun y ↦
    MvPolynomial.eval_rename ι y g
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hfI
    have hmk0 : mk f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfI
    have haeval : MvPolynomial.aeval (x ∘ ι) g = mk f := by
      dsimp only [f]
      rw [← MvPolynomial.aeval_rename]
      have hmk_eq : (mk : MvPolynomial (Fin D) ℝ →ₐ[ℝ] A) = MvPolynomial.aeval x := by
        ext r; simp [x]
      rw [hmk_eq]
    rw [← haeval] at hmk0
    exact hg_ne (hι_indep (by rw [hmk0, map_zero]))
  · exact (by exact_mod_cast MvPolynomial.totalDegree_rename_le ι g :
      (f.totalDegree : ℝ) ≤ (g.totalDegree : ℝ)).trans hg_deg
  · intro y hy
    have hπy : π y ∈ (polyZeroSet g)ᶜ := by simpa [polyZeroSet, hf_eval] using hy
    have hsub : {i : Fin m | P i ∈ connectedComponentIn (polyZeroSet f)ᶜ y} ⊆
        {i : Fin m | π (P i) ∈ connectedComponentIn (polyZeroSet g)ᶜ (π y)} := by
      intro i hi
      have hconn_img : IsPreconnected (π '' connectedComponentIn (polyZeroSet f)ᶜ y) :=
        isPreconnected_connectedComponentIn.image π hπ_cont.continuousOn
      have hsub_compl : π '' connectedComponentIn (polyZeroSet f)ᶜ y ⊆ (polyZeroSet g)ᶜ := by
        rintro _ ⟨z, hz, rfl⟩
        have hz' : z ∈ (polyZeroSet f)ᶜ := connectedComponentIn_subset _ _ hz
        simpa [polyZeroSet, hf_eval] using hz'
      have hπy_mem : π y ∈ π '' connectedComponentIn (polyZeroSet f)ᶜ y :=
        ⟨y, mem_connectedComponentIn hy, rfl⟩
      exact hconn_img.subset_connectedComponentIn hπy_mem hsub_compl ⟨P i, hi, rfl⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hg_comp (π y) hπy)

end PolynomialPartitioning

end Papers.arxiv_2504_05861
