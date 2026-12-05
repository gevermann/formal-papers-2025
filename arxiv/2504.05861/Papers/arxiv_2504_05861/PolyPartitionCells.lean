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

public import Papers.arxiv_2504_05861.BorsukUlam
public import Papers.arxiv_2504_05861.Defs
public import Papers.arxiv_2504_05861.MilnorThom
public import Papers.arxiv_2504_05861.SolymosiTao

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Basic

/-!
# Discrete Semialgebraic Partitioning without Points on the Partitioning Surface

This module builds the exact (zero-logarithmic-loss) finite semialgebraic partition engine used by
Theorems 2.4 (`thm:3hop`) and 3.3 (`thm:2hop`) of `arXiv:2504.05861`:

1. **Schwartz–Zippel Product-Grid Bound** (`card_eval_eq_zero_productGrid_le`): a nonzero
   polynomial `f : MvPolynomial (Fin D) ℝ` vanishes at most `f.totalDegree * L ^ (D - 1)` times on
   any `L ^ D` Cartesian product grid in `ℝ^D`.
2. **Open-Ball Semialgebraic Thickening** (`exists_thickened_semialgebraic_ball`): given finitely
   many points `P : Fin m → ℝ^D` and semialgebraic sets `S : Fin n → Set ℝ^D` of complexity
   `(s, Δ)`, there exist thickened semialgebraic sets `St v` of complexity `(2 * s, Δ)` and a
   radius `δ > 0` such that `y ∈ St v ↔ P i ∈ S v` for every `i`, `v`, and
   `y ∈ Metric.ball (P i) δ`.
3. **Exact Semialgebraic Partition** (`exists_semialg_finite_partition`): combining Open-Ball
   Thickening, Schwartz–Zippel grids, `thm_GK15`, Hall's Marriage Theorem, `MilnorThom`, and
   `SolymosiTao` yields a partition of `Fin m` into `q ≤ C_q * k` parts, each of size at most
   `max 1 (m / k)`, such that every `S v` splits at most `C_cross * k ^ (1 - 1 / D)` parts.
-/

namespace Papers.arxiv_2504_05861

public section

section SchwartzZippel

/-- **Schwartz–Zippel Lemma on a Cartesian Product Grid**: for any `D L : ℕ`, any family of
injective coordinate tables `g : Fin D → Fin L → ℝ`, and any nonzero `f : MvPolynomial (Fin D) ℝ`,
the number of grid points `a : Fin D → Fin L` at which `f` vanishes is at most
`f.totalDegree * L ^ (D - 1)`. -/
lemma card_eval_eq_zero_productGrid_le : ∀ {D L : ℕ}
    (g : Fin D → Fin L → ℝ), (∀ j : Fin D, Function.Injective (g j)) →
    ∀ (f : MvPolynomial (Fin D) ℝ), f ≠ 0 →
    ((Finset.univ : Finset (Fin D → Fin L)).filter fun a ↦
      MvPolynomial.eval (fun j ↦ g j (a j)) f = 0).card ≤
      f.totalDegree * L ^ (D - 1) := by
  intro D
  induction D with
  | zero =>
    intro L g _ f hf
    have hdeg0 : f.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun α _ ↦ by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp)
    have hconst : f = MvPolynomial.C (MvPolynomial.constantCoeff f) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc_ne : MvPolynomial.constantCoeff f ≠ 0 := by
      intro h0
      apply hf
      rw [hconst, h0, map_zero]
    have hemp : ((Finset.univ : Finset (Fin 0 → Fin L)).filter fun a ↦
        MvPolynomial.eval (fun j ↦ g j (a j)) f = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _
      rw [hconst, MvPolynomial.eval_C]
      exact hc_ne
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  | succ d ih =>
    intro L g hg f hf
    classical
    let p : Polynomial (MvPolynomial (Fin d) ℝ) := MvPolynomial.finSuccEquiv ℝ d f
    have hp_ne : p ≠ 0 := fun h0 ↦ hf ((MvPolynomial.finSuccEquiv ℝ d).injective (by
      rw [map_zero]; exact h0))
    let k : ℕ := p.natDegree
    let lc : MvPolynomial (Fin d) ℝ := p.coeff k
    have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    have hdeg_sum : lc.totalDegree + k ≤ f.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f k hlc_ne
    -- Split `a : Fin (d + 1) → Fin L` into `(a 0, Fin.tail a)`.
    let Z : Finset (Fin (d + 1) → Fin L) :=
      Finset.univ.filter fun a ↦ MvPolynomial.eval (fun j ↦ g j (a j)) f = 0
    let Zbad : Finset (Fin (d + 1) → Fin L) :=
      Z.filter fun a ↦ MvPolynomial.eval (fun j ↦ g j.succ (Fin.tail a j)) lc = 0
    let Zgood : Finset (Fin (d + 1) → Fin L) :=
      Z.filter fun a ↦ MvPolynomial.eval (fun j ↦ g j.succ (Fin.tail a j)) lc ≠ 0
    have hZ_sub : Z ⊆ Zbad ∪ Zgood := by
      intro a ha
      by_cases h0 : MvPolynomial.eval (fun j ↦ g j.succ (Fin.tail a j)) lc = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h0⟩)
    -- Bound `Zbad.card ≤ lc.totalDegree * L ^ d`.
    let TailBad : Finset (Fin d → Fin L) :=
      Finset.univ.filter fun a' ↦ MvPolynomial.eval (fun j ↦ g j.succ (a' j)) lc = 0
    have hTailBad_card : TailBad.card ≤ lc.totalDegree * L ^ (d - 1) :=
      ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ) lc hlc_ne
    have hZbad_card : Zbad.card ≤ lc.totalDegree * L ^ d := by
      have hsub : Zbad ⊆ (Finset.univ ×ˢ TailBad).image (fun pair : Fin L × (Fin d → Fin L) ↦
          Fin.cons pair.1 pair.2) := by
        intro a ha
        have hlc0 := (Finset.mem_filter.mp ha).2
        refine Finset.mem_image.mpr ⟨(a 0, Fin.tail a),
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlc0⟩⟩, ?_⟩
        ext i; cases i using Fin.cases <;> simp [Fin.tail]
      calc Zbad.card
          ≤ ((Finset.univ ×ˢ TailBad).image (fun pair : Fin L × (Fin d → Fin L) ↦
              Fin.cons pair.1 pair.2)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ ×ˢ TailBad).card := Finset.card_image_le
        _ = L * TailBad.card := by simp [Finset.card_product]
        _ ≤ L * (lc.totalDegree * L ^ (d - 1)) := Nat.mul_le_mul_left L hTailBad_card
        _ ≤ lc.totalDegree * L ^ d := by
            rcases Nat.eq_zero_or_pos d with rfl | hd_pos
            · have hlc_deg0 : lc.totalDegree = 0 :=
                Nat.eq_zero_of_le_zero (Finset.sup_le fun α _ ↦ by
                  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp)
              simp [hlc_deg0]
            · have hpow : L * L ^ (d - 1) = L ^ d := by
                rw [← pow_succ', Nat.sub_add_cancel hd_pos]
              exact le_of_eq (calc L * (lc.totalDegree * L ^ (d - 1))
                  = lc.totalDegree * (L * L ^ (d - 1)) := by ring
                _ = lc.totalDegree * L ^ d := by rw [hpow])
    -- Bound `Zgood.card ≤ k * L ^ d`: for each `a'`, `q := p.map (eval ...)` is nonzero of
    -- `natDegree ≤ k`, hence has at most `k` roots among `g 0 t` (`t : Fin L`).
    have hZgood_card : Zgood.card ≤ k * L ^ d := by
      let fiber (a' : Fin d → Fin L) : Finset (Fin (d + 1) → Fin L) :=
        Zgood.filter fun a ↦ Fin.tail a = a'
      have hsub : Zgood ⊆ (Finset.univ : Finset (Fin d → Fin L)).biUnion fiber := by
        intro a ha
        exact Finset.mem_biUnion.mpr ⟨Fin.tail a, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have hfiber_le : ∀ a' : Fin d → Fin L, (fiber a').card ≤ k := by
        intro a'
        by_cases hemp : (fiber a').Nonempty
        · obtain ⟨a₀, ha₀⟩ := hemp
          have hlc_nz : MvPolynomial.eval (fun j ↦ g j.succ (a' j)) lc ≠ 0 := by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₀).1).2
            rwa [(Finset.mem_filter.mp ha₀).2] at h1
          let q : Polynomial ℝ := p.map (MvPolynomial.eval (fun j ↦ g j.succ (a' j)))
          have hq_ne : q ≠ 0 := by
            intro h0
            have hc := congrArg (fun r : Polynomial ℝ ↦ r.coeff k) h0
            rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hc
            exact hlc_nz hc
          have hq_deg : q.natDegree ≤ k := Polynomial.natDegree_map_le
          have himg_sub : ((fiber a').image fun a ↦ g 0 (a 0)) ⊆ q.roots.toFinset := by
            intro t ht
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
            have ha_Z : a ∈ Z := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
            have ha_tail : Fin.tail a = a' := (Finset.mem_filter.mp ha).2
            have ha_zero : MvPolynomial.eval (fun j ↦ g j (a j)) f = 0 :=
              (Finset.mem_filter.mp ha_Z).2
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot]
            dsimp only [q, p]
            rw [← MvPolynomial.eval_eq_eval_mv_eval' (fun j ↦ g j.succ (a' j)) (g 0 (a 0)) f]
            have hcons : Fin.cons (g 0 (a 0)) (fun j ↦ g j.succ (a' j)) =
                fun j ↦ g j (a j) := by
              ext j; cases j using Fin.cases with
              | zero => simp
              | succ i => simp [← ha_tail, Fin.tail]
            rw [hcons]
            exact ha_zero
          have hinj : Set.InjOn (fun a : Fin (d + 1) → Fin L ↦ g 0 (a 0)) (fiber a') := by
            intro a₁ ha₁ a₂ ha₂ heq
            have h0 : a₁ 0 = a₂ 0 := hg 0 heq
            have ht1 : Fin.tail a₁ = a' := (Finset.mem_filter.mp ha₁).2
            have ht2 : Fin.tail a₂ = a' := (Finset.mem_filter.mp ha₂).2
            funext i; cases i using Fin.cases with
            | zero => exact h0
            | succ j =>
              have := congrFun (ht1.trans ht2.symm) j
              simpa [Fin.tail] using this
          calc (fiber a').card
              = ((fiber a').image fun a ↦ g 0 (a 0)).card :=
                  (Finset.card_image_of_injOn hinj).symm
            _ ≤ q.roots.toFinset.card := Finset.card_le_card himg_sub
            _ ≤ q.roots.card := Multiset.toFinset_card_le _
            _ ≤ q.natDegree := Polynomial.card_roots' q
            _ ≤ k := hq_deg
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
          exact Nat.zero_le _
      calc Zgood.card
          ≤ ∑ a' : Fin d → Fin L, (fiber a').card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _a' : Fin d → Fin L, k := Finset.sum_le_sum fun a' _ ↦ hfiber_le a'
        _ = k * L ^ d := by simp [mul_comm]
    calc Z.card
        ≤ (Zbad ∪ Zgood).card := Finset.card_le_card hZ_sub
      _ ≤ Zbad.card + Zgood.card := Finset.card_union_le _ _
      _ ≤ lc.totalDegree * L ^ d + k * L ^ d := Nat.add_le_add hZbad_card hZgood_card
      _ = (lc.totalDegree + k) * L ^ d := by ring
      _ ≤ f.totalDegree * L ^ ((d + 1) - 1) := Nat.mul_le_mul_right _ hdeg_sum

end SchwartzZippel

section Thickening

/-- Thickened sign extractor from the signs of `(p - ε/2, p + ε/2)`: returns `+1` when
`p > ε/2`, `-1` when `p < -ε/2`, and `0` when `-ε/2 ≤ p ≤ ε/2`. -/
private def thickSign (sMinus sPlus : SignType) : SignType :=
  if sMinus = 1 then 1 else if sPlus = -1 then -1 else 0

/-- **Open-Ball Semialgebraic Thickening**: given `m` points `P : Fin m → ℝ^D` and `n`
semialgebraic sets `S : Fin n → Set ℝ^D` of complexity `(s, Δ)`, there exist thickened
semialgebraic sets `St : Fin n → Set ℝ^D` of complexity `(2 * s, Δ)` and a radius `δ > 0` such
that `y ∈ St v ↔ P i ∈ S v` for every `i : Fin m`, `v : Fin n`, and `y ∈ Metric.ball (P i) δ`. -/
lemma exists_thickened_semialgebraic_ball {D m n s Δ : ℕ}
    (P : Fin m → (Fin D → ℝ)) (S : Fin n → Set (Fin D → ℝ))
    (hS : ∀ v : Fin n, HasBoundedDescriptionComplexity s Δ (S v)) :
    ∃ (St : Fin n → Set (Fin D → ℝ)) (δ : ℝ),
      0 < δ ∧
      (∀ v : Fin n, HasBoundedDescriptionComplexity (2 * s) Δ (St v)) ∧
      (∀ (i : Fin m) (y : Fin D → ℝ), y ∈ Metric.ball (P i) δ →
        ∀ v : Fin n, y ∈ St v ↔ P i ∈ S v) := by
  classical
  choose p Ψ hp_deg hS_eq using hS
  -- Choose `ε₀ > 0` strictly below every nonzero `|eval (P i) (p v a)|`.
  let allVals : Finset ℝ :=
    ((Finset.univ : Finset (Fin m × Fin n × Fin s)).image fun t ↦
      |MvPolynomial.eval (P t.1) (p t.2.1 t.2.2)|).filter fun r ↦ 0 < r
  let ε₀ : ℝ := if h : allVals.Nonempty then allVals.min' h / 2 else 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    split_ifs with h
    · have hm : 0 < allVals.min' h := (Finset.mem_filter.mp (Finset.min'_mem allVals h)).2
      linarith
    · norm_num
  have hε₀_lt : ∀ (i : Fin m) (v : Fin n) (a : Fin s),
      MvPolynomial.eval (P i) (p v a) ≠ 0 → ε₀ < |MvPolynomial.eval (P i) (p v a)| := by
    intro i v a hnz
    have hpos : 0 < |MvPolynomial.eval (P i) (p v a)| := abs_pos.mpr hnz
    have hmem : |MvPolynomial.eval (P i) (p v a)| ∈ allVals :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(i, v, a), Finset.mem_univ _, rfl⟩, hpos⟩
    have hne : allVals.Nonempty := ⟨_, hmem⟩
    have hmin_le : allVals.min' hne ≤ |MvPolynomial.eval (P i) (p v a)| :=
      Finset.min'_le allVals _ hmem
    have hmin_pos : 0 < allVals.min' hne := (Finset.mem_filter.mp (Finset.min'_mem allVals hne)).2
    dsimp only [ε₀]
    simp only [hne, ↓reduceDIte]
    linarith
  -- Define the `2 * s` shifted polynomials `q v` of degree `≤ Δ` and thickened sets `St v`.
  let q (v : Fin n) (b : Fin (2 * s)) : MvPolynomial (Fin D) ℝ :=
    if h : b.1 < s then
      p v ⟨b.1, h⟩ - MvPolynomial.C (ε₀ / 2)
    else
      p v ⟨b.1 - s, by omega⟩ + MvPolynomial.C (ε₀ / 2)
  have hq_deg : ∀ v b, (q v b).totalDegree ≤ Δ := by
    intro v b
    dsimp only [q]
    split_ifs with h
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hp_deg v ⟨b.1, h⟩) (by simp))
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp_deg v ⟨b.1 - s, _⟩) (by simp))
  let Ψt (v : Fin n) (σ : Fin (2 * s) → SignType) : Prop :=
    Ψ v fun a ↦ thickSign (σ ⟨a.1, by omega⟩) (σ ⟨s + a.1, by omega⟩)
  let St (v : Fin n) : Set (Fin D → ℝ) :=
    {x : Fin D → ℝ | Ψt v fun b ↦ SignType.sign (MvPolynomial.eval x (q v b))}
  have hSt_comp : ∀ v, HasBoundedDescriptionComplexity (2 * s) Δ (St v) :=
    fun v ↦ ⟨q v, Ψt v, hq_deg v, rfl⟩
  -- For each triple `(i, v, a)`, continuity gives a radius `δ_{i,v,a} > 0` on which the
  -- thickened sign matches `SignType.sign (eval (P i) (p v a))`!
  have hlocal : ∀ t : Fin m × Fin n × Fin s, ∃ δt : ℝ, 0 < δt ∧
      ∀ y ∈ Metric.ball (P t.1) δt,
        thickSign
          (SignType.sign (MvPolynomial.eval y (q t.2.1 ⟨t.2.2.1, by omega⟩)))
          (SignType.sign (MvPolynomial.eval y (q t.2.1 ⟨s + t.2.2.1, by omega⟩))) =
          SignType.sign (MvPolynomial.eval (P t.1) (p t.2.1 t.2.2)) := by
    rintro ⟨i, v, a⟩
    have hcont : Continuous (fun y : Fin D → ℝ ↦ MvPolynomial.eval y (p v a)) :=
      MvPolynomial.continuous_eval (p v a)
    have hq1 : ∀ y, MvPolynomial.eval y (q v ⟨a.1, by omega⟩) =
        MvPolynomial.eval y (p v a) - ε₀ / 2 := by
      intro y; simp [q, a.2]
    have hq2 : ∀ y, MvPolynomial.eval y (q v ⟨s + a.1, by omega⟩) =
        MvPolynomial.eval y (p v a) + ε₀ / 2 := by
      intro y
      have hnot : ¬ (s + a.1 < s) := by omega
      simp [q, hnot]
    obtain ⟨δt, hδt_pos, hδt⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt (ε₀ / 4) (by linarith)
    refine ⟨δt, hδt_pos, fun y hy ↦ ?_⟩
    have hclose : |MvPolynomial.eval y (p v a) - MvPolynomial.eval (P i) (p v a)| < ε₀ / 4 := by
      simpa [Real.dist_eq] using hδt hy
    rw [hq1, hq2]
    rcases lt_trichotomy (MvPolynomial.eval (P i) (p v a)) 0 with hneg | hzero | hpos
    · have hlt : MvPolynomial.eval (P i) (p v a) < -ε₀ := by
        have h1 := hε₀_lt i v a hneg.ne
        rw [abs_of_neg hneg] at h1; linarith
      have hy_lt : MvPolynomial.eval y (p v a) < -ε₀ / 2 := by linarith [(abs_lt.mp hclose).2]
      have hs1 : SignType.sign (MvPolynomial.eval y (p v a) - ε₀ / 2) = -1 :=
        sign_neg (by linarith)
      have hs2 : SignType.sign (MvPolynomial.eval y (p v a) + ε₀ / 2) = -1 :=
        sign_neg (by linarith)
      rw [hs1, hs2, sign_neg hneg]
      decide
    · have hy_abs : |MvPolynomial.eval y (p v a)| < ε₀ / 2 := by
        rw [hzero, sub_zero] at hclose; linarith
      have hs1 : SignType.sign (MvPolynomial.eval y (p v a) - ε₀ / 2) = -1 :=
        sign_neg (by linarith [(abs_lt.mp hy_abs).2])
      have hs2 : SignType.sign (MvPolynomial.eval y (p v a) + ε₀ / 2) = 1 :=
        sign_pos (by linarith [(abs_lt.mp hy_abs).1])
      rw [hs1, hs2, hzero, sign_zero]
      decide
    · have hgt : ε₀ < MvPolynomial.eval (P i) (p v a) := by
        have h1 := hε₀_lt i v a hpos.ne'
        rw [abs_of_pos hpos] at h1; linarith
      have hy_gt : ε₀ / 2 < MvPolynomial.eval y (p v a) := by linarith [(abs_lt.mp hclose).1]
      have hs1 : SignType.sign (MvPolynomial.eval y (p v a) - ε₀ / 2) = 1 :=
        sign_pos (by linarith)
      rw [hs1, sign_pos hpos]
      simp [thickSign]
  choose δOf hδOf_pos hδOf_spec using hlocal
  let δ : ℝ := if h : (Finset.univ : Finset (Fin m × Fin n × Fin s)).Nonempty then
    Finset.univ.inf' h δOf else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]; intro t _; exact hδOf_pos t
    · norm_num
  refine ⟨St, δ, hδ_pos, hSt_comp, fun i y hy v ↦ ?_⟩
  rw [hS_eq v]
  dsimp only [St, Ψt, Set.mem_ofPred_eq]
  have hfun : (fun a : Fin s ↦
      thickSign (SignType.sign (MvPolynomial.eval y (q v ⟨a.1, by omega⟩)))
        (SignType.sign (MvPolynomial.eval y (q v ⟨s + a.1, by omega⟩)))) =
      (fun a : Fin s ↦ SignType.sign (MvPolynomial.eval (P i) (p v a))) := by
    funext a
    have hne : (Finset.univ : Finset (Fin m × Fin n × Fin s)).Nonempty :=
      ⟨(i, v, a), Finset.mem_univ _⟩
    have hδ_le : δ ≤ δOf (i, v, a) := by
      dsimp only [δ]; simp only [hne, ↓reduceDIte]
      exact Finset.inf'_le δOf (Finset.mem_univ (i, v, a))
    exact hδOf_spec (i, v, a) y (Metric.ball_subset_ball hδ_le hy)
  rw [hfun]

end Thickening

section FinitePartition

/-- A range `S ⊆ ℝ^D` **splits** a part `A ⊆ Fin m` of points `P : Fin m → ℝ^D` if `A` contains
both a point inside `S` and a point outside `S`. -/
@[expose] def SplitsPart {D m : ℕ} (P : Fin m → (Fin D → ℝ)) (S : Set (Fin D → ℝ))
    (A : Finset (Fin m)) : Prop :=
  (∃ i ∈ A, P i ∈ S) ∧ (∃ j ∈ A, P j ∉ S)

/-- **Exact Discrete Semialgebraic Partition** (powering `thm:3hop` and `thm:2hop`,
`main.tex:415-432`): for every `D ≥ 1` and complexity bounds `(s, Δ)`, there exist constants
`C_q > 0` and `C_cross > 0` such that for every `m n k : ℕ` with `2 ≤ k`, every `m` points
`P : Fin m → ℝ^D`, and every `n` semialgebraic sets `S : Fin n → Set ℝ^D` of complexity `(s, Δ)`,
there exist `q : ℕ` and an assignment `partOf : Fin m → Fin q` such that:
1. `(q : ℝ) ≤ C_q * (k : ℝ)`,
2. every part `{i | partOf i = c}` has cardinality at most `max 1 (m / k)`, and
3. every `S v` splits at most `C_cross * (k : ℝ) ^ (1 - 1 / (D : ℝ))` parts. -/
theorem exists_semialg_finite_partition (D s Δ : ℕ) (hD : 1 ≤ D) :
    ∃ (C_q C_cross : ℝ), 0 < C_q ∧ 0 < C_cross ∧
      ∀ (m n k : ℕ) (_hk : 2 ≤ k)
        (P : Fin m → (Fin D → ℝ)) (S : Fin n → Set (Fin D → ℝ)),
        (∀ v : Fin n, HasBoundedDescriptionComplexity s Δ (S v)) →
        ∃ (q : ℕ) (partOf : Fin m → Fin q),
          (q : ℝ) ≤ C_q * (k : ℝ) ∧
          (∀ c : Fin q, (Finset.univ.filter fun i ↦ partOf i = c).card ≤ max 1 (m / k)) ∧
          ∀ v : Fin n,
            ({c : Fin q |
              SplitsPart P (S v) (Finset.univ.filter fun i ↦ partOf i = c)}.ncard : ℝ) ≤
              C_cross * (k : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) := by
  classical
  obtain ⟨C_GK, hC_GK_pos, hGK⟩ := thm_GK15 D hD
  -- Degree scaling constant `A_deg := C_GK * 4^(1/D) + 2` so `R_deg ≤ A_deg * k^(1/D)`.
  let A_deg : ℝ := C_GK * (4 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) + 2
  have hA_deg_pos : 0 < A_deg := by positivity
  -- Cell-count constant `C_q := max 1 ((2 * A_deg + 1) ^ D)`.
  let C_q : ℝ := max 1 ((2 * A_deg + 1) ^ D)
  have hC_q_pos : 0 < C_q := by positivity
  -- Crossing constant `C_cross := max 1 (4 * s * D * Δ * (2 * Δ * A_deg + 2 * Δ^2 + 1)^(D - 1))`.
  let C_cross : ℝ :=
    max 1 ((4 * (s : ℝ) * (D : ℝ) * (Δ : ℝ)) *
      (2 * (Δ : ℝ) * A_deg + 2 * (Δ : ℝ) ^ 2 + 1) ^ (D - 1))
  have hC_cross_pos : 0 < C_cross := by positivity
  refine ⟨C_q, C_cross, hC_q_pos, hC_cross_pos, fun m n k hk P S hS ↦ ?_⟩
  -- Trivial small-`m` branch (`m < k`): put every point in its own singleton part!
  by_cases hmk : m < k
  · refine ⟨m, fun i ↦ i, ?_, ?_, ?_⟩
    · have hm_le : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk.le
      calc (m : ℝ) ≤ 1 * (k : ℝ) := by linarith
        _ ≤ C_q * (k : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg k)
    · intro c
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ i = c) = {c} := by
        ext i; simp
      rw [hfilt, Finset.card_singleton]
      exact le_max_left 1 _
    · intro v
      have hemp : {c : Fin m |
          SplitsPart P (S v) (Finset.univ.filter fun i ↦ i = c)} = ∅ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨i, hi, hiS⟩, ⟨j, hj, hjS⟩⟩
        have hic : i = c := (Finset.mem_filter.mp hi).2
        have hjc : j = c := (Finset.mem_filter.mp hj).2
        subst hic; subst hjc
        exact hjS hiS
      rw [hemp, Set.ncard_empty, Nat.cast_zero]
      positivity
  -- Main branch: `k ≤ m` (so `B := m / k ≥ 1` and `m / (2 * k) ≤ B`).
  have hkm : k ≤ m := Nat.le_of_not_lt hmk
  let B : ℕ := m / k
  have hB_pos : 1 ≤ B := Nat.div_pos hkm (by omega)
  have hmaxB : max 1 (m / k) = B := max_eq_right hB_pos
  have hm_le_2Bk : (m : ℝ) ≤ 2 * (B : ℝ) * (k : ℝ) := by
    have hdiv : m < (B + 1) * k := by
      have h1 := Nat.div_add_mod m k
      have h2 := Nat.mod_lt m (show 0 < k by omega)
      dsimp only [B]
      nlinarith
    have hnat : m ≤ 2 * B * k := by
      have : B + 1 ≤ 2 * B := by omega
      nlinarith
    exact_mod_cast hnat
  -- Step 1: thicken all `S v` so each `P i` has an open ball `Metric.ball (P i) δ` on which
  -- `y ∈ St v ↔ P i ∈ S v`.
  obtain ⟨St, δ, hδ_pos, hSt_comp, hSt_ball⟩ := exists_thickened_semialgebraic_ball P S hS
  -- Step 2: choose grid side `L = 4 * R_deg + 1` where `R_deg = ⌈C_GK * (4 * k)^(1/D)⌉ + 1`.
  let R_deg : ℕ := Nat.ceil (C_GK * ((4 * k : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ))) + 1
  have hR_le : (R_deg : ℝ) ≤ A_deg * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) (by positivity)
    have hceil : (Nat.ceil (C_GK * ((4 * k : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ))) : ℝ) ≤
        C_GK * ((4 * k : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmul : ((4 * k : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) =
        (4 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg k)]
    dsimp only [R_deg, A_deg]
    rw [Nat.cast_add, Nat.cast_one, hmul]
    rw [hmul] at hceil
    nlinarith
  let L : ℕ := 4 * R_deg + 1
  have hL_ge5 : 5 ≤ L := by dsimp only [L, R_deg]; omega
  -- Grid point `gridPt i a` lies inside `Metric.ball (P i) δ`.
  let gridCoord (i : Fin m) (j : Fin D) (t : Fin L) : ℝ :=
    P i j + ((t.1 : ℝ) / (L : ℝ)) * (δ / 2)
  have hgridCoord_inj : ∀ i j, Function.Injective (gridCoord i j) := by
    intro i j t₁ t₂ h
    dsimp only [gridCoord] at h
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hdiv : (t₁.1 : ℝ) / (L : ℝ) = (t₂.1 : ℝ) / (L : ℝ) := by
      have h1 : ((t₁.1 : ℝ) / (L : ℝ)) * (δ / 2) = ((t₂.1 : ℝ) / (L : ℝ)) * (δ / 2) := by
        linarith
      exact mul_right_cancel₀ (by linarith : δ / 2 ≠ 0) h1
    have hnat : (t₁.1 : ℝ) = (t₂.1 : ℝ) := by
      have := congrArg (· * (L : ℝ)) hdiv
      rwa [div_mul_cancel₀ _ hLpos.ne', div_mul_cancel₀ _ hLpos.ne'] at this
    exact Fin.ext (by exact_mod_cast hnat)
  let gridPt (i : Fin m) (a : Fin D → Fin L) : Fin D → ℝ := fun j ↦ gridCoord i j (a j)
  have hgridPt_ball : ∀ i a, gridPt i a ∈ Metric.ball (P i) δ := by
    intro i a
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro j
    dsimp only [gridPt, gridCoord]
    rw [Real.dist_eq, add_sub_cancel_left]
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hlt1 : ((a j).1 : ℝ) / (L : ℝ) < 1 := (div_lt_one hLpos).mpr (by exact_mod_cast (a j).2)
    have hnn : 0 ≤ ((a j).1 : ℝ) / (L : ℝ) := by positivity
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  -- Step 3: apply `thm_GK15` to all `m * L ^ D` grid points with parameter `k' = 4 * k`.
  let eGrid : Fin (m * L ^ D) ≃ Fin m × (Fin D → Fin L) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let Pgrid : Fin (m * L ^ D) → (Fin D → ℝ) := fun idx ↦ gridPt (eGrid idx).1 (eGrid idx).2
  have hk'_gt1 : 1 < 4 * k := by omega
  have hk'_lt : 4 * k < m * L ^ D := by
    have hLD : 5 ≤ L ^ D := by
      calc 5 ≤ L := hL_ge5
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ D := Nat.pow_le_pow_right (by omega) hD
    nlinarith
  obtain ⟨f, hf_ne, hf_degR, hf_cap⟩ := hGK (m * L ^ D) (4 * k) Pgrid hk'_gt1 hk'_lt
  have hf_deg : f.totalDegree ≤ R_deg := by
    have hceil : f.totalDegree ≤ Nat.ceil (C_GK * ((4 * k : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ))) :=
      (Nat.cast_le (α := ℝ)).mp (hf_degR.trans (Nat.le_ceil _))
    dsimp only [R_deg]; omega
  -- Step 4: by Schwartz–Zippel, every `i : Fin m` has at least `L ^ D / 2` grid points outside
  -- `Z(f)`.
  let goodGrid (i : Fin m) : Finset (Fin D → Fin L) :=
    Finset.univ.filter fun a ↦ gridPt i a ∈ (polyZeroSet f)ᶜ
  have hgoodGrid_card : ∀ i : Fin m, L ^ D ≤ 2 * (goodGrid i).card := by
    intro i
    let badGrid := Finset.univ.filter fun a : Fin D → Fin L ↦
      MvPolynomial.eval (gridPt i a) f = 0
    have hbad_le : badGrid.card ≤ R_deg * L ^ (D - 1) :=
      (card_eval_eq_zero_productGrid_le (gridCoord i) (hgridCoord_inj i) f hf_ne).trans
        (Nat.mul_le_mul_right _ hf_deg)
    have hsum : (goodGrid i).card + badGrid.card = L ^ D := by
      have hdisj : Disjoint (goodGrid i) badGrid := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp ha2).2
      have hunion : goodGrid i ∪ badGrid = Finset.univ := by
        ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_compl_iff, mem_polyZeroSet_iff, goodGrid, badGrid]
        exact ⟨fun _ ↦ trivial, fun _ ↦ em' _⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      simp
    have hLD_eq : L ^ D = L * L ^ (D - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hD]
    have h2bad : 2 * badGrid.card ≤ L ^ D := by
      calc 2 * badGrid.card ≤ 2 * (R_deg * L ^ (D - 1)) := Nat.mul_le_mul_left 2 hbad_le
        _ = (2 * R_deg) * L ^ (D - 1) := by ring
        _ ≤ L * L ^ (D - 1) := Nat.mul_le_mul_right _ (by dsimp only [L]; omega)
        _ = L ^ D := hLD_eq.symm
    omega
  -- Step 5: enumerate the finitely many connected components of `(polyZeroSet f)ᶜ`.
  have hcomp_fin := (ncard_components_compl_polyZeroSet_le f hf_deg).1
  have hcomp_ncard := (ncard_components_compl_polyZeroSet_le f hf_deg).2
  let comps : Finset (Set (Fin D → ℝ)) := hcomp_fin.toFinset
  have hcomps_card : comps.card ≤ (2 * R_deg + 1) ^ D := by
    rw [← Set.ncard_eq_toFinset_card _ hcomp_fin]
    exact hcomp_ncard
  -- Step 6: build Hall's bipartite neighborhoods `N i ⊆ comps × Fin B` and verify Hall's condition!
  let hitComps (i : Fin m) : Finset (Set (Fin D → ℝ)) :=
    comps.filter fun C ↦ ∃ a ∈ goodGrid i, gridPt i a ∈ C
  let N (i : Fin m) : Finset (Set (Fin D → ℝ) × Fin B) := (hitComps i) ×ˢ Finset.univ
  have hhall : ∀ A : Finset (Fin m), A.card ≤ (A.biUnion N).card := by
    intro A
    let U : Finset (Set (Fin D → ℝ)) := A.biUnion hitComps
    have hcard_rhs : (A.biUnion N).card = U.card * B := by
      have heq : A.biUnion N = U ×ˢ (Finset.univ : Finset (Fin B)) := by
        ext ⟨C, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, and_true, N, U]
      rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hcard_rhs]
    -- Count in `ℝ` using fractional weights `w(i, C) = |{a ∈ goodGrid i | gridPt i a ∈ C}| /
    -- |goodGrid i|`.
    have hL_posR : (0 : ℝ) < ((L ^ D : ℕ) : ℝ) := by positivity
    have hgood_posR : ∀ i : Fin m, (0 : ℝ) < ((goodGrid i).card : ℝ) := fun i ↦ by
      have h1 := hgoodGrid_card i
      have h2 : 0 < L ^ D := pow_pos (by omega) D
      exact_mod_cast (by omega : 0 < (goodGrid i).card)
    have hrow : ∀ i ∈ A,
        (1 : ℝ) = ∑ C ∈ U,
          (((goodGrid i).filter fun a ↦ gridPt i a ∈ C).card : ℝ) / ((goodGrid i).card : ℝ) := by
      intro i hiA
      rw [← Finset.sum_div, eq_div_iff (hgood_posR i).ne', one_mul]
      norm_cast
      have hpart : goodGrid i = U.biUnion fun C ↦ (goodGrid i).filter fun a ↦ gridPt i a ∈ C := by
        ext a; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ha
          let C₀ := connectedComponentIn (polyZeroSet f)ᶜ (gridPt i a)
          have hC₀_comps : C₀ ∈ comps :=
            hcomp_fin.mem_toFinset.mpr ⟨gridPt i a, (Finset.mem_filter.mp ha).2, rfl⟩
          have haC₀ : gridPt i a ∈ C₀ := mem_connectedComponentIn (Finset.mem_filter.mp ha).2
          have hC₀_hit : C₀ ∈ hitComps i :=
            Finset.mem_filter.mpr ⟨hC₀_comps, a, ha, haC₀⟩
          exact ⟨C₀, Finset.mem_biUnion.mpr ⟨i, hiA, hC₀_hit⟩, ha, haC₀⟩
        · rintro ⟨_, _, ha, _⟩; exact ha
      have hdisj : Set.PairwiseDisjoint (U : Set (Set (Fin D → ℝ)))
          (fun C ↦ (goodGrid i).filter fun a ↦ gridPt i a ∈ C) := by
        intro C₁ hC₁ C₂ hC₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha1 ha2
        have hC₁_mem : C₁ ∈ comps := (Finset.mem_filter.mp
          (Finset.mem_biUnion.mp hC₁).choose_spec.2).1
        have hC₂_mem : C₂ ∈ comps := (Finset.mem_filter.mp
          (Finset.mem_biUnion.mp hC₂).choose_spec.2).1
        obtain ⟨x₁, _, rfl⟩ := hcomp_fin.mem_toFinset.mp hC₁_mem
        obtain ⟨x₂, _, rfl⟩ := hcomp_fin.mem_toFinset.mp hC₂_mem
        have heq1 := connectedComponentIn_eq (Finset.mem_filter.mp ha1).2
        have heq2 := connectedComponentIn_eq (Finset.mem_filter.mp ha2).2
        exact hne (heq1.trans heq2.symm)
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion hdisj
    have hcol : ∀ C ∈ U,
        (∑ i ∈ A, (((goodGrid i).filter fun a ↦ gridPt i a ∈ C).card : ℝ) /
          ((goodGrid i).card : ℝ)) ≤ (B : ℝ) := by
      intro C hCU
      have hC_comps : C ∈ comps := (Finset.mem_filter.mp
        (Finset.mem_biUnion.mp hCU).choose_spec.2).1
      obtain ⟨xC, hxC, rfl⟩ := hcomp_fin.mem_toFinset.mp hC_comps
      -- Every `(i, a)` with `gridPt i a ∈ C` injects into `{idx | Pgrid idx ∈ C}`!
      have hsum_nat : (∑ i ∈ A, ((goodGrid i).filter fun a ↦
          gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card) ≤
          (m * L ^ D) / (4 * k) := by
        let bigS : Finset (Fin m × (Fin D → Fin L)) :=
          (A.sigma fun i ↦ (goodGrid i).filter fun a ↦
            gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).map
          ⟨fun p ↦ (p.1, p.2), fun p q h ↦ by
            cases p; cases q; cases h; rfl⟩
        have hbig_card : bigS.card = ∑ i ∈ A, ((goodGrid i).filter fun a ↦
            gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card := by
          simp [bigS]
        rw [← hbig_card]
        have hsub : ((bigS.image eGrid.symm : Finset (Fin (m * L ^ D))) : Set (Fin (m * L ^ D))) ⊆
            {idx : Fin (m * L ^ D) | Pgrid idx ∈ connectedComponentIn (polyZeroSet f)ᶜ xC} := by
          intro idx hidx
          obtain ⟨⟨i, a⟩, hia, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hidx)
          simp only [bigS, Finset.mem_map, Finset.mem_sigma] at hia
          obtain ⟨⟨i', a'⟩, ⟨_, ha'⟩, heq⟩ := hia
          cases heq
          simpa [Pgrid] using (Finset.mem_filter.mp ha').2
        calc bigS.card
            = (bigS.image eGrid.symm).card :=
                (Finset.card_image_of_injective _ eGrid.symm.injective).symm
          _ = ((bigS.image eGrid.symm : Finset _) : Set _).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ ({idx | Pgrid idx ∈ connectedComponentIn (polyZeroSet f)ᶜ xC}).ncard :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (m * L ^ D) / (4 * k) := hf_cap xC hxC
      have hterm : ∀ i ∈ A,
          (((goodGrid i).filter fun a ↦
            gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card : ℝ) /
            ((goodGrid i).card : ℝ) ≤
          (2 / ((L ^ D : ℕ) : ℝ)) *
            (((goodGrid i).filter fun a ↦
              gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card : ℝ) := by
        intro i _
        rw [div_eq_mul_inv, mul_comm (2 / ((L ^ D : ℕ) : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [le_div_iff₀ hL_posR, inv_mul_le_iff₀ (hgood_posR i)]
        have h1 : ((L ^ D : ℕ) : ℝ) ≤ 2 * ((goodGrid i).card : ℝ) := by
          exact_mod_cast hgoodGrid_card i
        linarith
      have hcapR : (((m * L ^ D) / (4 * k) : ℕ) : ℝ) ≤
          ((m : ℝ) * ((L ^ D : ℕ) : ℝ)) / (4 * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : ((m * L ^ D) / (4 * k)) * (4 * k) ≤ m * L ^ D :=
          Nat.div_mul_le_self (m * L ^ D) (4 * k)
        have hR : ((((m * L ^ D) / (4 * k)) * (4 * k) : ℕ) : ℝ) ≤ ((m * L ^ D : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        push_cast at hR ⊢
        linarith
      calc (∑ i ∈ A, (((goodGrid i).filter fun a ↦
              gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card : ℝ) /
            ((goodGrid i).card : ℝ))
          ≤ ∑ i ∈ A, (2 / ((L ^ D : ℕ) : ℝ)) *
              (((goodGrid i).filter fun a ↦
                gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (2 / ((L ^ D : ℕ) : ℝ)) *
              ((∑ i ∈ A, ((goodGrid i).filter fun a ↦
                gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
        _ ≤ (2 / ((L ^ D : ℕ) : ℝ)) * (((m * L ^ D) / (4 * k) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsum_nat) (by positivity)
        _ ≤ (2 / ((L ^ D : ℕ) : ℝ)) * (((m : ℝ) * ((L ^ D : ℕ) : ℝ)) / (4 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hcapR (by positivity)
        _ = (m : ℝ) / (2 * (k : ℝ)) := by
            field_simp [hL_posR.ne', (show (k : ℝ) ≠ 0 by positivity)]
            ring
        _ ≤ (B : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            linarith [hm_le_2Bk]
    have hA_leR : (A.card : ℝ) ≤ (U.card : ℝ) * (B : ℝ) := by
      calc (A.card : ℝ) = ∑ _i ∈ A, (1 : ℝ) := by simp
        _ = ∑ i ∈ A, ∑ C ∈ U,
              (((goodGrid i).filter fun a ↦ gridPt i a ∈ C).card : ℝ) /
              ((goodGrid i).card : ℝ) :=
            Finset.sum_congr rfl hrow
        _ = ∑ C ∈ U, ∑ i ∈ A,
              (((goodGrid i).filter fun a ↦ gridPt i a ∈ C).card : ℝ) /
              ((goodGrid i).card : ℝ) :=
            Finset.sum_comm
        _ ≤ ∑ _C ∈ U, (B : ℝ) := Finset.sum_le_sum hcol
        _ = (U.card : ℝ) * (B : ℝ) := by simp
    exact_mod_cast hA_leR
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hhall
  -- Step 7: index `comps` by `Fin comps.card` and verify all three properties!
  let eComp : Fin comps.card ≃ comps := comps.equivFin.symm
  let compSub (i : Fin m) : comps :=
    ⟨(φ i).1, (Finset.mem_filter.mp (Finset.mem_product.mp (hφ_mem i)).1).1⟩
  let partOf : Fin m → Fin comps.card := fun i ↦ eComp.symm (compSub i)
  refine ⟨comps.card, partOf, ?_, ?_, ?_⟩
  · -- (1) `comps.card ≤ C_q * k`.
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) (by positivity)
    have hbase : 2 * (R_deg : ℝ) + 1 ≤ (2 * A_deg + 1) * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
      nlinarith [hR_le]
    have hpow_k : ((k : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ D = (k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k),
        one_div_mul_cancel (by positivity), Real.rpow_one]
    calc (comps.card : ℝ)
        ≤ (((2 * R_deg + 1) ^ D : ℕ) : ℝ) := Nat.cast_le.mpr hcomps_card
      _ = (2 * (R_deg : ℝ) + 1) ^ D := by push_cast; ring
      _ ≤ ((2 * A_deg + 1) * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ D :=
          pow_le_pow_left₀ (by positivity) hbase D
      _ = (2 * A_deg + 1) ^ D * ((k : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ D := mul_pow _ _ D
      _ = (2 * A_deg + 1) ^ D * (k : ℝ) := by rw [hpow_k]
      _ ≤ C_q * (k : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg k)
  · -- (2) Each part has cardinality `≤ max 1 (m / k) = B`.
    intro c
    rw [hmaxB]
    have hinj : Set.InjOn (fun i : Fin m ↦ (φ i).2)
        (Finset.univ.filter fun i ↦ partOf i = c) := by
      intro i₁ hi₁ i₂ hi₂ heq2
      have h1 : partOf i₁ = c := (Finset.mem_filter.mp hi₁).2
      have h2 : partOf i₂ = c := (Finset.mem_filter.mp hi₂).2
      have hcomp_eq : compSub i₁ = compSub i₂ := eComp.symm.injective (h1.trans h2.symm)
      have heq1 : (φ i₁).1 = (φ i₂).1 := congrArg Subtype.val hcomp_eq
      exact hφ_inj (Prod.ext heq1 heq2)
    calc (Finset.univ.filter fun i ↦ partOf i = c).card
        = ((Finset.univ.filter fun i ↦ partOf i = c).image fun i ↦ (φ i).2).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = B := by simp
  · -- (3) Every `S v` splits at most `C_cross * k ^ (1 - 1 / D)` parts!
    intro v
    let splitSet : Finset (Fin comps.card) :=
      Finset.univ.filter fun c ↦
        SplitsPart P (S v) (Finset.univ.filter fun i ↦ partOf i = c)
    have hsplit_ncard : ({c : Fin comps.card |
        SplitsPart P (S v) (Finset.univ.filter fun i ↦ partOf i = c)}).ncard = splitSet.card := by
      have hset : ({c : Fin comps.card |
          SplitsPart P (S v) (Finset.univ.filter fun i ↦ partOf i = c)}) = (splitSet : Set _) := by
        ext c; simp [splitSet]
      rw [hset, Set.ncard_coe_finset]
    rw [hsplit_ncard]
    -- For each `c ∈ splitSet`, pick a representative `rep c ∈ (polyZeroSet f)ᶜ` generating
    -- `(eComp c).1`, and show `Crosses (St v) (connectedComponentIn (polyZeroSet f)ᶜ (rep c))`!
    have hrep_ex : ∀ c : Fin comps.card,
        ∃ x ∈ (polyZeroSet f)ᶜ, connectedComponentIn (polyZeroSet f)ᶜ x = (eComp c).1 :=
      fun c ↦ hcomp_fin.mem_toFinset.mp (eComp c).2
    choose rep hrep_nz hrep_eq using hrep_ex
    have hrep_inj : Function.Injective rep := by
      intro c₁ c₂ heq
      have h1 : (eComp c₁).1 = (eComp c₂).1 :=
        (hrep_eq c₁).symm.trans (by rw [heq]; exact hrep_eq c₂)
      exact eComp.injective (Subtype.ext h1)
    let X : Finset (Fin D → ℝ) := splitSet.image rep
    have hX_card : X.card = splitSet.card := Finset.card_image_of_injective splitSet hrep_inj
    have hX_nz : ∀ x ∈ X, x ∈ (polyZeroSet f)ᶜ := by
      intro x hx
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      exact hrep_nz c
    have hX_disj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
        connectedComponentIn (polyZeroSet f)ᶜ x ≠ connectedComponentIn (polyZeroSet f)ᶜ y := by
      intro x hx y hy hne heq
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hy
      have hc : c₁ = c₂ :=
        eComp.injective (Subtype.ext ((hrep_eq c₁).symm.trans (heq.trans (hrep_eq c₂))))
      exact hne (congrArg rep hc)
    have hX_cross : ∀ x ∈ X, Crosses (St v) (connectedComponentIn (polyZeroSet f)ᶜ x) := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨i₁, hi₁, hi₁S⟩, ⟨i₂, hi₂, hi₂S⟩⟩ := (Finset.mem_filter.mp hc).2
      have hC1 : (φ i₁).1 = (eComp c).1 := by
        have h1 : partOf i₁ = c := (Finset.mem_filter.mp hi₁).2
        have h2 : compSub i₁ = eComp c := (eComp.symm_apply_eq).mp h1
        exact congrArg Subtype.val h2
      have hC2 : (φ i₂).1 = (eComp c).1 := by
        have h1 : partOf i₂ = c := (Finset.mem_filter.mp hi₂).2
        have h2 : compSub i₂ = eComp c := (eComp.symm_apply_eq).mp h1
        exact congrArg Subtype.val h2
      obtain ⟨a₁, _, ha₁C⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp (hφ_mem i₁)).1).2
      obtain ⟨a₂, _, ha₂C⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp (hφ_mem i₂)).1).2
      rw [hC1, ← hrep_eq c] at ha₁C
      rw [hC2, ← hrep_eq c] at ha₂C
      refine ⟨⟨gridPt i₁ a₁, ha₁C, (hSt_ball i₁ _ (hgridPt_ball i₁ a₁) v).mpr hi₁S⟩,
        ⟨gridPt i₂ a₂, ha₂C, fun hmem ↦ hi₂S ((hSt_ball i₂ _ (hgridPt_ball i₂ a₂) v).mp hmem)⟩⟩
    have hST := card_crossed_components_by_semialgebraic_le hD f hf_deg (hSt_comp v) X
      hX_nz hX_disj hX_cross
    rw [hX_card] at hST
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) (by positivity)
    have hinner : 2 * (Δ : ℝ) * (R_deg : ℝ) + 2 * (Δ : ℝ) ^ 2 + 1 ≤
        (2 * (Δ : ℝ) * A_deg + 2 * (Δ : ℝ) ^ 2 + 1) * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
      have h1 : 2 * (Δ : ℝ) * (R_deg : ℝ) ≤
          2 * (Δ : ℝ) * A_deg * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hR_le (show 0 ≤ 2 * (Δ : ℝ) by positivity)
        linarith
      have h2 : (2 * (Δ : ℝ) ^ 2 + 1) ≤
          (2 * (Δ : ℝ) ^ 2 + 1) * (k : ℝ) ^ ((1 : ℝ) / (D : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hk1
      linarith
    have hpow_exp : ((k : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ (D - 1) =
        (k : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
      congr 1
      have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
      rw [Nat.cast_sub hD, Nat.cast_one]
      field_simp [hDne]
    calc (splitSet.card : ℝ)
        ≤ ((2 * s * (2 * D * Δ * (2 * Δ * R_deg + 2 * Δ ^ 2 + 1) ^ (D - 1)) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hST
      _ = (4 * (s : ℝ) * (D : ℝ) * (Δ : ℝ)) *
            (2 * (Δ : ℝ) * (R_deg : ℝ) + 2 * (Δ : ℝ) ^ 2 + 1) ^ (D - 1) := by
          push_cast; ring
      _ ≤ (4 * (s : ℝ) * (D : ℝ) * (Δ : ℝ)) *
            ((2 * (Δ : ℝ) * A_deg + 2 * (Δ : ℝ) ^ 2 + 1) *
              (k : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ (D - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinner (D - 1))
            (by positivity)
      _ = ((4 * (s : ℝ) * (D : ℝ) * (Δ : ℝ)) *
            (2 * (Δ : ℝ) * A_deg + 2 * (Δ : ℝ) ^ 2 + 1) ^ (D - 1)) *
            (k : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) := by
          rw [mul_pow, hpow_exp]; ring
      _ ≤ C_cross * (k : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end FinitePartition

end

end Papers.arxiv_2504_05861
