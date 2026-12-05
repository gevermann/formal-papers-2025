module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.LocalHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Lieb–Robinson Bounds and Space-Truncation Approximation (`arXiv:2512.10247`, Appendix B)

This module proves the repaired Lieb–Robinson spatial-truncation bound (`lem:LRbounds`,
`main.tex:626–632`) and the space-truncation approximation lemma (`lem:space_truncation_approx`,
`main.tex:639–644`) of Chi-Fang Chen and Robbie King, *"Catalytic Tomography of Ground States"*
(`arXiv:2512.10247`), building on the lattice geometry and local Hamiltonian definitions in
`Papers.arxiv_2512_10247.LocalHamiltonian`.

## Main results

* `lieb_robinson_bound`: for any geometrically local `q`-body (`q ≥ 1`), diameter-`< R` (`R ≥ 2`)
  Hamiltonian `H` on `[L]^D`, observable `A` with `‖A‖ ≤ 1` supported on `A_supp`, radius `r`
  with hop count `ℓ = ⌊r / (R - 1)⌋ ≥ 1`, and any `t : ℝ`,
  `‖A_{H_r}(t) - A_H(t)‖ ≤ |A_supp| (c |t|)^ℓ / ℓ!` with `c = lrConstant R q D`.
* `lieb_robinson_bound_nearest_neighbor`: specialization to `R = 2` (nearest-neighbor interactions),
  recovering literal exponent `r` for all `r ≥ 1`.
* `space_truncation_approximation`: Lemma `lem:space_truncation_approx` (`main.tex:639–644`).
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator
open Matrix MeasureTheory

section RepairedLiebRobinson

variable {D L R q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Active local-interaction support sets (`|S| ≤ q` and `diam(S) < R`). -/
private def activeSets (D L R q : ℕ) : Finset (Finset (Lattice D L)) :=
  Finset.univ.filter fun S : Finset (Lattice D L) ↦ S.card ≤ q ∧ setDiam S < R

/-- Active neighbors of a support set `S`: all active sets intersecting `S`. -/
private def activeNbrs (D L R q : ℕ) (S : Finset (Lattice D L)) :
    Finset (Finset (Lattice D L)) :=
  (activeSets D L R q).filter fun Z ↦ ¬Disjoint Z S

/-- Cardinality of `activeNbrs D L R q S` is at most `lrBranching R q D` for any active `S`. -/
private theorem card_activeNbrs_le (hR : 1 ≤ R) {S : Finset (Lattice D L)}
    (hS : S ∈ activeSets D L R q) :
    (activeNbrs D L R q S).card ≤ lrBranching R q D := by
  have hS_card : S.card ≤ q := (Finset.mem_filter.mp hS).2.1
  have hsub : activeNbrs D L R q S ⊆
      Finset.univ.filter fun Z : Finset (Lattice D L) ↦ ¬Disjoint Z S ∧ setDiam Z < R := by
    intro Z hZ
    simp only [activeNbrs, activeSets, Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
    exact ⟨hZ.2, hZ.1.2⟩
  rw [lrBranching_eq]
  calc
    (activeNbrs D L R q S).card
      ≤ (Finset.univ.filter fun Z : Finset (Lattice D L) ↦ ¬Disjoint Z S ∧ setDiam Z < R).card :=
        Finset.card_le_card hsub
    _ ≤ S.card * siteDegreeBound R D := card_subsets_intersecting_le hR S
    _ ≤ q * siteDegreeBound R D := Nat.mul_le_mul_right _ hS_card

/-- Walk counts `walkCount D L R q A_supp m S` counting `m`-step overlapping chains of active sets
from `A_supp` to `S`. -/
private def walkCount (D L R q : ℕ) (A_supp : Finset (Lattice D L)) :
    ℕ → Finset (Lattice D L) → ℕ
  | 0, S => if S ∈ activeSets D L R q ∧ ¬Disjoint S A_supp then 1 else 0
  | m + 1, S =>
      if S ∈ activeSets D L R q then ∑ Z ∈ activeNbrs D L R q S, walkCount D L R q A_supp m Z
      else 0

/-- If `walkCount D L R q A_supp m S > 0`, then every site of `S` lies within Manhattan distance
`(m + 1) * (R - 1)` of `A_supp`. -/
private theorem withinRadius_of_walkCount_pos (hR : 1 ≤ R) (A_supp : Finset (Lattice D L)) :
    ∀ (m : ℕ) (S : Finset (Lattice D L)), 0 < walkCount D L R q A_supp m S →
      withinRadius ((m + 1) * (R - 1)) A_supp S := by
  intro m
  induction m with
  | zero =>
    intro S hpos
    simp only [walkCount] at hpos
    have hcond : S ∈ activeSets D L R q ∧ ¬Disjoint S A_supp := by
      by_contra hnot; simp [hnot] at hpos
    have hdiam : setDiam S < R := (Finset.mem_filter.mp hcond.1).2.2
    obtain ⟨y, hyS, hyA⟩ := Finset.not_disjoint_iff.mp hcond.2
    rw [withinRadius_iff]
    intro x hxS
    refine ⟨y, hyA, ?_⟩
    have h1 := manhattanDist_le_setDiam hxS hyS
    omega
  | succ m ih =>
    intro S hpos
    simp only [walkCount] at hpos
    have hS : S ∈ activeSets D L R q := by
      by_contra hnot; simp [hnot] at hpos
    simp only [hS, ↓reduceIte] at hpos
    obtain ⟨Z, hZ_nbr, hZ_pos⟩ : ∃ Z ∈ activeNbrs D L R q S, 0 < walkCount D L R q A_supp m Z := by
      by_contra hall
      push Not at hall
      have h0 : ∑ Z ∈ activeNbrs D L R q S, walkCount D L R q A_supp m Z = 0 :=
        Finset.sum_eq_zero fun Z hZ ↦ Nat.eq_zero_of_le_zero (hall Z hZ)
      omega
    have hZ_rad := (withinRadius_iff _ _ _).mp (ih Z hZ_pos)
    have hnot_disj : ¬Disjoint Z S := (Finset.mem_filter.mp hZ_nbr).2
    obtain ⟨w, hwZ, hwS⟩ := Finset.not_disjoint_iff.mp hnot_disj
    obtain ⟨y, hyA, hwy⟩ := hZ_rad w hwZ
    have hdiam : setDiam S < R := (Finset.mem_filter.mp hS).2.2
    rw [withinRadius_iff]
    intro x hxS
    refine ⟨y, hyA, ?_⟩
    have hxw := manhattanDist_le_setDiam hxS hwS
    have htri := manhattanDist_triangle x w y
    have hstep : (m + 1 + 1) * (R - 1) = (m + 1) * (R - 1) + (R - 1) := by ring
    omega

/-- Total `m`-step walk count over all active sets `S` is at most
`A_supp.card * siteDegreeBound R D * (lrBranching R q D) ^ m`. -/
private theorem sum_walkCount_le (hR : 1 ≤ R) (A_supp : Finset (Lattice D L)) (m : ℕ) :
    ∑ S ∈ activeSets D L R q, walkCount D L R q A_supp m S ≤
      A_supp.card * siteDegreeBound R D * (lrBranching R q D) ^ m := by
  induction m with
  | zero =>
    simp only [pow_zero, mul_one, walkCount]
    have h1 :
        ∑ S ∈ activeSets D L R q,
          (if S ∈ activeSets D L R q ∧ ¬Disjoint S A_supp then 1 else 0) =
        ((activeSets D L R q).filter fun S ↦ ¬Disjoint S A_supp).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun S hS ↦ by simp [hS]
    rw [h1]
    have hsub : (activeSets D L R q).filter (fun S ↦ ¬Disjoint S A_supp) ⊆
        Finset.univ.filter fun S : Finset (Lattice D L) ↦ ¬Disjoint S A_supp ∧ setDiam S < R := by
      intro S hS
      simp only [activeSets, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact ⟨hS.2, hS.1.2⟩
    exact (Finset.card_le_card hsub).trans (card_subsets_intersecting_le hR A_supp)
  | succ m ih =>
    have hrew : ∑ S ∈ activeSets D L R q, walkCount D L R q A_supp (m + 1) S =
        ∑ Z ∈ activeSets D L R q, (activeNbrs D L R q Z).card * walkCount D L R q A_supp m Z := by
      calc
        ∑ S ∈ activeSets D L R q, walkCount D L R q A_supp (m + 1) S
          = ∑ S ∈ activeSets D L R q,
              ∑ Z ∈ activeNbrs D L R q S, walkCount D L R q A_supp m Z := by
              refine Finset.sum_congr rfl fun S hS ↦ by simp [walkCount, hS]
        _ = ∑ S ∈ activeSets D L R q, ∑ Z ∈ activeSets D L R q,
              if ¬Disjoint Z S then walkCount D L R q A_supp m Z else 0 := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [activeNbrs, Finset.sum_filter]
        _ = ∑ Z ∈ activeSets D L R q, ∑ S ∈ activeSets D L R q,
              if ¬Disjoint S Z then walkCount D L R q A_supp m Z else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun Z _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
              simp [disjoint_comm]
        _ = ∑ Z ∈ activeSets D L R q,
              (activeNbrs D L R q Z).card * walkCount D L R q A_supp m Z := by
              refine Finset.sum_congr rfl fun Z _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              rfl
    rw [hrew]
    calc
      ∑ Z ∈ activeSets D L R q, (activeNbrs D L R q Z).card * walkCount D L R q A_supp m Z
        ≤ ∑ Z ∈ activeSets D L R q, lrBranching R q D * walkCount D L R q A_supp m Z :=
          Finset.sum_le_sum fun Z hZ ↦ Nat.mul_le_mul_right _ (card_activeNbrs_le hR hZ)
      _ = lrBranching R q D * ∑ Z ∈ activeSets D L R q, walkCount D L R q A_supp m Z := by
          rw [← Finset.mul_sum]
      _ ≤ lrBranching R q D * (A_supp.card * siteDegreeBound R D * (lrBranching R q D) ^ m) :=
          Nat.mul_le_mul_left _ ih
      _ = A_supp.card * siteDegreeBound R D * (lrBranching R q D) ^ (m + 1) := by
          rw [pow_succ]; ring

/-- Elementary commutator norm bound `‖[X, Y]‖ ≤ 2 ‖X‖ ‖Y‖`. -/
private theorem l2_opNorm_comm_le (X Y : Matrix ι ι ℂ) :
    ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  calc
    ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = 2 * ‖X‖ * ‖Y‖ := by ring

/-- Elementary power integral `∫_0^a u^k du = a^(k + 1) / (k + 1)`. -/
private theorem intervalIntegral_pow_zero (a : ℝ) (k : ℕ) :
    ∫ u in (0 : ℝ)..a, u ^ k = a ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun x : ℝ ↦ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (u ^ k) u := fun u _ ↦ by
    have h1 := ((hasDerivAt_id u).pow (k + 1)).div_const ((k + 1 : ℕ) : ℝ)
    refine h1.congr_deriv ?_
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [id_eq, mul_one, Nat.add_sub_cancel]
    field_simp [hk]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 a)
  rw [hftc, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]

/-- Finite sum commutes with interval integration for interval-integrable summands. -/
private theorem intervalIntegral_finset_sum {α : Type*} {s : Finset α} {a b : ℝ}
    {f : α → ℝ → ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hx := hf x (Finset.mem_insert_self x s)
    have hs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
      have h := IntervalIntegrable.sum s hs
      have hfun : (∑ i ∈ s, f i) = fun u ↦ ∑ i ∈ s, f i u := by ext u; simp
      rwa [hfun] at h
    simp_rw [Finset.sum_insert hxs]
    rw [intervalIntegral.integral_add hx hsum_int, ih hs]

/-- Finite sums of continuous real functions are continuous. -/
private theorem continuous_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun u ↦ ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert x s hxs ih =>
    have hx := hf x (Finset.mem_insert_self x s)
    have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hxs]
    exact hx.add hs

/-- Interaction-picture derivative: if `H_tot = H_rest + H_nbr`, then
`d/du [e^{-i H_rest u} A_{H_tot}(u) e^{i H_rest u}] =
  i e^{-i H_rest u} [H_nbr, A_{H_tot}(u)] e^{i H_rest u}`. -/
private theorem interaction_picture_hasDerivAt {H_tot H_rest H_nbr : Matrix ι ι ℂ}
    (hsplit : H_tot = H_rest + H_nbr) (A : Matrix ι ι ℂ) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ timeEvolution H_rest (-s) * heisenbergEvol H_tot A s * timeEvolution H_rest s)
      (Complex.I • (timeEvolution H_rest (-u) *
        (H_nbr * heisenbergEvol H_tot A u - heisenbergEvol H_tot A u * H_nbr) *
        timeEvolution H_rest u)) u := by
  have h1 := (hasDerivAt_timeEvolution H_rest (-u)).scomp u (hasDerivAt_neg u)
  have h2 := hasDerivAt_heisenbergEvol H_tot A u
  have h3 := hasDerivAt_timeEvolution H_rest u
  have hprod := (h1.mul h2).mul h3
  have hcomm1 : (Complex.I • H_rest) * timeEvolution H_rest (-u) =
      timeEvolution H_rest (-u) * (Complex.I • H_rest) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, commute_timeEvolution_of_commute rfl]
  have hev_comm : heisenbergEvol H_tot (H_tot * A - A * H_tot) u =
      H_tot * heisenbergEvol H_tot A u - heisenbergEvol H_tot A u * H_tot := by
    have hc1 := commute_timeEvolution_of_commute (rfl : H_tot * H_tot = H_tot * H_tot) u
    have hc2 := commute_timeEvolution_of_commute (rfl : H_tot * H_tot = H_tot * H_tot) (-u)
    rw [heisenbergEvol_eq_mul, heisenbergEvol_eq_mul, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [← Matrix.mul_assoc, hc1]; simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hc2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  refine hprod.congr_deriv ?_
  change ((-1 : ℝ) • ((Complex.I • H_rest) * timeEvolution H_rest (-u)) *
        heisenbergEvol H_tot A u +
      timeEvolution H_rest (-u) *
        (Complex.I • heisenbergEvol H_tot (H_tot * A - A * H_tot) u)) *
        timeEvolution H_rest u +
      (timeEvolution H_rest (-u) * heisenbergEvol H_tot A u) *
        ((Complex.I • H_rest) * timeEvolution H_rest u) = _
  rw [hcomm1, hev_comm, hsplit]
  simp only [neg_smul, one_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_add, smul_sub]
  abel

/-- Commutator derivative helper: if `H_tot = H_rest + H_nbr`, then `Y(u) = [X(u), h_S]` has
derivative `[dX(u), h_S]` where `X(u) = e^{-i H_rest u} A(u) e^{i H_rest u}`. -/
private theorem interaction_comm_hasDerivAt {H_tot H_rest H_nbr : Matrix ι ι ℂ}
    (hsplit : H_tot = H_rest + H_nbr) (A h_S : Matrix ι ι ℂ) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (timeEvolution H_rest (-s) * heisenbergEvol H_tot A s * timeEvolution H_rest s) * h_S -
        h_S * (timeEvolution H_rest (-s) * heisenbergEvol H_tot A s * timeEvolution H_rest s))
      (Complex.I • (timeEvolution H_rest (-u) *
          (H_nbr * heisenbergEvol H_tot A u - heisenbergEvol H_tot A u * H_nbr) *
          timeEvolution H_rest u) * h_S -
        h_S * (Complex.I • (timeEvolution H_rest (-u) *
          (H_nbr * heisenbergEvol H_tot A u - heisenbergEvol H_tot A u * H_nbr) *
          timeEvolution H_rest u))) u := by
  have h1 := (interaction_picture_hasDerivAt hsplit A u).mul (hasDerivAt_const u h_S)
  have h2 := (hasDerivAt_const u h_S).mul (interaction_picture_hasDerivAt hsplit A u)
  exact (h1.sub h2).congr_deriv (by simp)

/-- Pure matrix interaction-picture FTC bound: if `H_tot = H_rest + H_nbr`, `H_rest` is Hermitian
and commutes with `h_S`, and `‖h_S‖ ≤ 1`, then
`‖[A(t), h_S]‖ ≤ ‖[A, h_S]‖ + 2 ∫_0^{|t|} ‖[H_nbr, A(±u)]‖ du`. -/
private theorem matrix_commutator_ftc {H_tot H_rest H_nbr : Matrix ι ι ℂ}
    (hsplit : H_tot = H_rest + H_nbr) (hrest_herm : H_rest.IsHermitian)
    {h_S : Matrix ι ι ℂ} (hrest_comm : H_rest * h_S = h_S * H_rest) (hhS_norm : ‖h_S‖ ≤ 1)
    (A : Matrix ι ι ℂ) (t : ℝ) :
    let sgn : ℝ := if 0 ≤ t then 1 else -1
    ‖heisenbergEvol H_tot A t * h_S - h_S * heisenbergEvol H_tot A t‖ ≤
      ‖A * h_S - h_S * A‖ +
        2 * ∫ u in (0 : ℝ)..|t|,
          ‖H_nbr * heisenbergEvol H_tot A (sgn * u) -
            heisenbergEvol H_tot A (sgn * u) * H_nbr‖ := by
  intro sgn
  let Y : ℝ → Matrix ι ι ℂ := fun u ↦
    (timeEvolution H_rest (-u) * heisenbergEvol H_tot A u * timeEvolution H_rest u) * h_S -
    h_S * (timeEvolution H_rest (-u) * heisenbergEvol H_tot A u * timeEvolution H_rest u)
  have hY_norm : ∀ u : ℝ,
      ‖Y u‖ = ‖heisenbergEvol H_tot A u * h_S - h_S * heisenbergEvol H_tot A u‖ := by
    intro u
    have hc1 := commute_timeEvolution_of_commute hrest_comm u
    have hc2 := commute_timeEvolution_of_commute hrest_comm (-u)
    have hY_conj : Y u = timeEvolution H_rest (-u) *
        (heisenbergEvol H_tot A u * h_S - h_S * heisenbergEvol H_tot A u) *
        timeEvolution H_rest u := by
      simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← hc1, ← Matrix.mul_assoc h_S (timeEvolution H_rest (-u)), ← hc2, Matrix.mul_assoc]
    rw [hY_conj, l2_opNorm_mul_unitary (timeEvolution_mem_unitaryGroup hrest_herm u),
      l2_opNorm_unitary_mul (timeEvolution_mem_unitaryGroup hrest_herm (-u))]
  have hsgn_abs : sgn * |t| = t := by
    simp only [sgn]; split_ifs with ht
    · rw [abs_of_nonneg ht, one_mul]
    · rw [abs_of_neg (lt_of_not_ge ht)]; ring
  let Ys : ℝ → Matrix ι ι ℂ := fun u ↦ Y (sgn * u)
  let dYs : ℝ → Matrix ι ι ℂ := fun u ↦
    sgn • (Complex.I • (timeEvolution H_rest (-(sgn * u)) *
        (H_nbr * heisenbergEvol H_tot A (sgn * u) - heisenbergEvol H_tot A (sgn * u) * H_nbr) *
        timeEvolution H_rest (sgn * u)) * h_S -
      h_S * (Complex.I • (timeEvolution H_rest (-(sgn * u)) *
        (H_nbr * heisenbergEvol H_tot A (sgn * u) - heisenbergEvol H_tot A (sgn * u) * H_nbr) *
        timeEvolution H_rest (sgn * u))))
  have hYs_deriv : ∀ u : ℝ, HasDerivAt Ys (dYs u) u := fun u ↦
    (interaction_comm_hasDerivAt hsplit A h_S (sgn * u)).scomp u
      (by simpa using (hasDerivAt_id u).const_mul sgn)
  have hc_heis : Continuous (fun u : ℝ ↦ heisenbergEvol H_tot A (sgn * u)) :=
    (continuous_heisenbergEvol H_tot A).comp ((continuous_const (y := sgn)).mul continuous_id)
  have hYs_cont : Continuous dYs := by
    have hc1 : Continuous (fun u : ℝ ↦ timeEvolution H_rest (-(sgn * u))) :=
      (continuous_timeEvolution H_rest).comp ((continuous_const (y := sgn)).mul continuous_id).neg
    have hc3 : Continuous (fun u : ℝ ↦ timeEvolution H_rest (sgn * u)) :=
      (continuous_timeEvolution H_rest).comp ((continuous_const (y := sgn)).mul continuous_id)
    have hmid : Continuous (fun u : ℝ ↦ Complex.I • (timeEvolution H_rest (-(sgn * u)) *
        (H_nbr * heisenbergEvol H_tot A (sgn * u) - heisenbergEvol H_tot A (sgn * u) * H_nbr) *
        timeEvolution H_rest (sgn * u))) :=
      (continuous_const (y := Complex.I)).smul
        ((hc1.mul (((continuous_const (y := H_nbr)).mul hc_heis).sub
          (hc_heis.mul (continuous_const (y := H_nbr))))).mul hc3)
    exact (continuous_const (y := sgn)).smul
      ((hmid.mul (continuous_const (y := h_S))).sub ((continuous_const (y := h_S)).mul hmid))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := |t|)
    (fun u _ ↦ hYs_deriv u) (hYs_cont.intervalIntegrable 0 |t|)
  have hYs_0 : Ys 0 = A * h_S - h_S * A := by
    simp only [Ys, Y, mul_zero, neg_zero, timeEvolution_zero, heisenbergEvol_zero,
      Matrix.one_mul, Matrix.mul_one]
  have hYs_t : Ys |t| = Y t := by simp only [Ys, hsgn_abs]
  have hY_tri : ‖Y t‖ ≤ ‖Ys 0‖ + ‖Ys |t| - Ys 0‖ := by
    rw [← hYs_t]
    calc
      ‖Ys |t|‖ = ‖Ys 0 + (Ys |t| - Ys 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Ys 0‖ + ‖Ys |t| - Ys 0‖ := norm_add_le _ _
  rw [← hY_norm t]
  refine hY_tri.trans ?_
  rw [← hftc, hYs_0]
  refine add_le_add le_rfl ?_
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := |t|)
    (μ := volume) (f := dYs) (abs_nonneg t)
  have hpt : ∀ u : ℝ,
      ‖dYs u‖ ≤
        2 * ‖H_nbr * heisenbergEvol H_tot A (sgn * u) -
          heisenbergEvol H_tot A (sgn * u) * H_nbr‖ := by
    intro u
    have hsgn1 : ‖sgn‖ = 1 := by simp only [sgn]; split_ifs <;> norm_num
    set M := Complex.I • (timeEvolution H_rest (-(sgn * u)) *
      (H_nbr * heisenbergEvol H_tot A (sgn * u) - heisenbergEvol H_tot A (sgn * u) * H_nbr) *
      timeEvolution H_rest (sgn * u))
    change ‖sgn • (M * h_S - h_S * M)‖ ≤ _
    rw [norm_smul, hsgn1, one_mul]
    have hM_norm : ‖M‖ =
        ‖H_nbr * heisenbergEvol H_tot A (sgn * u) - heisenbergEvol H_tot A (sgn * u) * H_nbr‖ := by
      simp only [M, norm_smul, Complex.norm_I, one_mul,
        l2_opNorm_mul_unitary (timeEvolution_mem_unitaryGroup hrest_herm _),
        l2_opNorm_unitary_mul (timeEvolution_mem_unitaryGroup hrest_herm _)]
    calc
      ‖M * h_S - h_S * M‖ ≤ 2 * ‖M‖ * ‖h_S‖ := l2_opNorm_comm_le M h_S
      _ ≤ 2 * ‖M‖ * 1 := mul_le_mul_of_nonneg_left hhS_norm (by positivity)
      _ = 2 * ‖M‖ := mul_one _
      _ = 2 * ‖H_nbr * heisenbergEvol H_tot A (sgn * u) -
            heisenbergEvol H_tot A (sgn * u) * H_nbr‖ := by rw [hM_norm]
  have hc_rhs : Continuous (fun u : ℝ ↦
      2 * ‖H_nbr * heisenbergEvol H_tot A (sgn * u) - heisenbergEvol H_tot A (sgn * u) * H_nbr‖) :=
    continuous_const.mul
      ((((continuous_const (y := H_nbr)).mul hc_heis).sub
        (hc_heis.mul (continuous_const (y := H_nbr)))).norm)
  refine hnorm_le.trans ?_
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (abs_nonneg t)
    (hYs_cont.norm.intervalIntegrable 0 |t|) (hc_rhs.intervalIntegrable 0 |t|)
    (fun u _ ↦ hpt u)
  exact hmono.trans_eq (intervalIntegral.integral_const_mul _ _)

/-- **Interaction-picture differential inequality** for `f(S, t) = ‖[A(t), h_S]‖`:
for every active `S` and `t : ℝ`,
`‖[A(t), h_S]‖ ≤ ‖[A, h_S]‖ + 2 ∑_{Z ∈ activeNbrs S} ∫_0^{|t|} ‖[A(±u), h_Z]‖ du`. -/
private theorem commutator_integral_ineq (H : LocalHamiltonian D L R q ι)
    (A : Matrix ι ι ℂ) (S : Finset (Lattice D L)) (t : ℝ) :
    ‖heisenbergEvol H.ham A t * H.term S - H.term S * heisenbergEvol H.ham A t‖ ≤
      ‖A * H.term S - H.term S * A‖ +
        2 * ∑ Z ∈ activeNbrs D L R q S,
          ∫ u in (0 : ℝ)..|t|,
            ‖heisenbergEvol H.ham A (if 0 ≤ t then u else -u) * H.term Z -
              H.term Z * heisenbergEvol H.ham A (if 0 ≤ t then u else -u)‖ := by
  set H_rest : Matrix ι ι ℂ := ∑ Z with Disjoint Z S, H.term Z
  set H_nbr : Matrix ι ι ℂ := ∑ Z with ¬Disjoint Z S, H.term Z
  have hH_split : H.ham = H_rest + H_nbr := by
    rw [LocalHamiltonian.ham_eq]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun Z ↦ Disjoint Z S) H.term).symm
  have hH_rest_herm : H_rest.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun Z _ ↦ (H.isHermitian Z).eq
  have hH_rest_comm : H_rest * H.term S = H.term S * H_rest := by
    rw [Finset.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun Z hZ ↦ H.comm_disjoint Z S (Finset.mem_filter.mp hZ).2
  have hH_nbr_eq : H_nbr = ∑ Z ∈ activeNbrs D L R q S, H.term Z := by
    symm
    refine Finset.sum_subset (fun Z hZ ↦ ?_) (fun Z hZ hnot ↦ ?_)
    · simp only [activeNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
      exact hZ.2
    · simp only [activeNbrs, activeSets, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and] at hZ hnot
      by_cases hcard : Z.card ≤ q
      · have hdiam : R ≤ setDiam Z := by
          by_contra hlt; exact hnot ⟨hcard, Nat.lt_of_not_ge hlt⟩ hZ
        exact H.eq_zero_of_diam_ge Z hdiam
      · exact H.eq_zero_of_card_gt Z (Nat.lt_of_not_ge hcard)
  let sgn : ℝ := if 0 ≤ t then 1 else -1
  have hsgn_eq : ∀ u : ℝ, (if 0 ≤ t then u else -u) = sgn * u := fun u ↦ by
    simp only [sgn]; split_ifs <;> ring
  have hftc := matrix_commutator_ftc hH_split hH_rest_herm hH_rest_comm (H.norm_le_one S) A t
  refine hftc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  have hc_heis : Continuous (fun u : ℝ ↦ heisenbergEvol H.ham A (sgn * u)) :=
    (continuous_heisenbergEvol H.ham A).comp ((continuous_const (y := sgn)).mul continuous_id)
  have hc_lhs : Continuous (fun u : ℝ ↦
      ‖H_nbr * heisenbergEvol H.ham A (sgn * u) - heisenbergEvol H.ham A (sgn * u) * H_nbr‖) :=
    (((continuous_const (y := H_nbr)).mul hc_heis).sub
      (hc_heis.mul (continuous_const (y := H_nbr)))).norm
  have hint_rhs : ∀ Z ∈ activeNbrs D L R q S,
      IntervalIntegrable (fun u : ℝ ↦
        ‖heisenbergEvol H.ham A (sgn * u) * H.term Z -
          H.term Z * heisenbergEvol H.ham A (sgn * u)‖) volume 0 |t| := fun Z _ ↦
    (((hc_heis.mul continuous_const).sub (continuous_const.mul hc_heis)).norm).intervalIntegrable
      0 |t|
  have hc_rhs : Continuous (fun u : ℝ ↦ ∑ Z ∈ activeNbrs D L R q S,
      ‖heisenbergEvol H.ham A (sgn * u) * H.term Z -
        H.term Z * heisenbergEvol H.ham A (sgn * u)‖) :=
    continuous_finset_sum_real _ fun Z _ ↦
      ((hc_heis.mul continuous_const).sub (continuous_const.mul hc_heis)).norm
  have hpt : ∀ u : ℝ,
      ‖H_nbr * heisenbergEvol H.ham A (sgn * u) - heisenbergEvol H.ham A (sgn * u) * H_nbr‖ ≤
      ∑ Z ∈ activeNbrs D L R q S,
        ‖heisenbergEvol H.ham A (sgn * u) * H.term Z -
          H.term Z * heisenbergEvol H.ham A (sgn * u)‖ := by
    intro u
    rw [hH_nbr_eq, Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Z _ ↦ ?_)
    rw [norm_sub_rev]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (abs_nonneg t)
    (hc_lhs.intervalIntegrable 0 |t|) (hc_rhs.intervalIntegrable 0 |t|) (fun u _ ↦ hpt u)
  refine hmono.trans_eq ?_
  rw [intervalIntegral_finset_sum hint_rhs]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  simp_rw [hsgn_eq]

/-- Iterated `N`-step Lieb–Robinson commutator bound for any active `S` and `t : ℝ`. -/
private theorem commutator_iterated_bound (hR : 1 ≤ R)
    (H : LocalHamiltonian D L R q ι) {A : Matrix ι ι ℂ} {A_supp : Finset (Lattice D L)}
    (hAnorm : ‖A‖ ≤ 1) (hsupp : H.IsSupportedOn A A_supp) :
    ∀ (N : ℕ) (S : Finset (Lattice D L)), S ∈ activeSets D L R q → ∀ t : ℝ,
      ‖heisenbergEvol H.ham A t * H.term S - H.term S * heisenbergEvol H.ham A t‖ ≤
        2 * (∑ m ∈ Finset.range N,
          (walkCount D L R q A_supp m S : ℝ) * (2 * |t|) ^ m / (m.factorial : ℝ)) +
        2 * (2 * (lrBranching R q D : ℝ) * |t|) ^ N / (N.factorial : ℝ) := by
  intro N
  induction N with
  | zero =>
    intro S _ t
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    calc
      ‖heisenbergEvol H.ham A t * H.term S - H.term S * heisenbergEvol H.ham A t‖
        ≤ 2 * ‖heisenbergEvol H.ham A t‖ * ‖H.term S‖ := l2_opNorm_comm_le _ _
      _ = 2 * ‖A‖ * ‖H.term S‖ := by rw [l2_opNorm_heisenbergEvol H.isHermitian_ham]
      _ ≤ 2 * 1 * 1 := by gcongr; exact H.norm_le_one S
      _ = 2 := by ring
  | succ N ih =>
    intro S hS t
    have hstep := commutator_integral_ineq H A S t
    have h0_le : ‖A * H.term S - H.term S * A‖ ≤
        2 * (walkCount D L R q A_supp 0 S : ℝ) := by
      simp only [walkCount, hS, true_and]
      by_cases hdisj : Disjoint S A_supp
      · rw [(H.isSupportedOn_iff A A_supp).mp hsupp S hdisj, sub_self, norm_zero]
        simp [hdisj]
      · simp only [hdisj, not_false_eq_true, ↓reduceIte, Nat.cast_one, mul_one]
        calc
          ‖A * H.term S - H.term S * A‖ ≤ 2 * ‖A‖ * ‖H.term S‖ := l2_opNorm_comm_le _ _
          _ ≤ 2 * 1 * 1 := by gcongr; exact H.norm_le_one S
          _ = 2 := by ring
    have hZ_int : ∀ Z ∈ activeNbrs D L R q S,
        ∫ u in (0 : ℝ)..|t|,
          ‖heisenbergEvol H.ham A (if 0 ≤ t then u else -u) * H.term Z -
            H.term Z * heisenbergEvol H.ham A (if 0 ≤ t then u else -u)‖ ≤
        ∑ m ∈ Finset.range N,
            (walkCount D L R q A_supp m Z : ℝ) * (2 ^ m * |t| ^ (m + 1) /
              ((m + 1).factorial : ℝ)) * 2 +
          2 * (2 * (lrBranching R q D : ℝ)) ^ N * |t| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      intro Z hZ
      have hZ_act : Z ∈ activeSets D L R q := (Finset.mem_filter.mp hZ).1
      set sgn : ℝ := if 0 ≤ t then 1 else -1
      have hsgn_eq : ∀ u : ℝ, (if 0 ≤ t then u else -u) = sgn * u := fun u ↦ by
        simp only [sgn]; split_ifs <;> ring
      have hc_lhs : Continuous (fun u : ℝ ↦
          ‖heisenbergEvol H.ham A (if 0 ≤ t then u else -u) * H.term Z -
            H.term Z * heisenbergEvol H.ham A (if 0 ≤ t then u else -u)‖) := by
        simp_rw [hsgn_eq]
        have hc : Continuous (fun u : ℝ ↦ heisenbergEvol H.ham A (sgn * u)) :=
          (continuous_heisenbergEvol H.ham A).comp ((continuous_const (y := sgn)).mul continuous_id)
        exact ((hc.mul continuous_const).sub (continuous_const.mul hc)).norm
      have hpt_le : ∀ u ∈ Set.Icc (0 : ℝ) |t|,
          ‖heisenbergEvol H.ham A (if 0 ≤ t then u else -u) * H.term Z -
            H.term Z * heisenbergEvol H.ham A (if 0 ≤ t then u else -u)‖ ≤
          (∑ m ∈ Finset.range N,
            2 * (walkCount D L R q A_supp m Z : ℝ) * (2 ^ m / (m.factorial : ℝ)) * u ^ m) +
          2 * (2 * (lrBranching R q D : ℝ)) ^ N / (N.factorial : ℝ) * u ^ N := by
        intro u hu
        have hu_abs : |if 0 ≤ t then u else -u| = u := by
          split_ifs
          · exact abs_of_nonneg hu.1
          · rw [abs_neg, abs_of_nonneg hu.1]
        have hih := ih Z hZ_act (if 0 ≤ t then u else -u)
        rw [hu_abs] at hih
        refine hih.trans_eq ?_
        rw [Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_pow]; ring
        · rw [mul_pow]; ring
      have hc_rhs : Continuous (fun u : ℝ ↦
          (∑ m ∈ Finset.range N,
            2 * (walkCount D L R q A_supp m Z : ℝ) * (2 ^ m / (m.factorial : ℝ)) * u ^ m) +
          2 * (2 * (lrBranching R q D : ℝ)) ^ N / (N.factorial : ℝ) * u ^ N) := by
        fun_prop
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (abs_nonneg t)
        (hc_lhs.intervalIntegrable 0 |t|) (hc_rhs.intervalIntegrable 0 |t|) hpt_le
      refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_add
          ((Continuous.intervalIntegrable (by fun_prop) 0 |t|))
          ((Continuous.intervalIntegrable (by fun_prop) 0 |t|)),
        intervalIntegral_finset_sum (fun m _ ↦
          Continuous.intervalIntegrable (by fun_prop) 0 |t|)]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_zero,
          Nat.factorial_succ, Nat.cast_mul]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hm1, hmf]
      · rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_zero,
          Nat.factorial_succ, Nat.cast_mul]
        have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hNf : (N.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hN1, hNf]
    refine hstep.trans ?_
    have hsum_Z := Finset.sum_le_sum hZ_int
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul] at hsum_Z
    have hnbr_le : ((activeNbrs D L R q S).card : ℝ) ≤ (lrBranching R q D : ℝ) := by
      exact_mod_cast card_activeNbrs_le hR hS
    have htail : 2 * (((activeNbrs D L R q S).card : ℝ) *
        (2 * (2 * (lrBranching R q D : ℝ)) ^ N * |t| ^ (N + 1) / ((N + 1).factorial : ℝ))) ≤
        2 * (2 * (lrBranching R q D : ℝ) * |t|) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      calc
        2 * (((activeNbrs D L R q S).card : ℝ) *
            (2 * (2 * (lrBranching R q D : ℝ)) ^ N * |t| ^ (N + 1) / ((N + 1).factorial : ℝ)))
          ≤ 2 * ((lrBranching R q D : ℝ) *
              (2 * (2 * (lrBranching R q D : ℝ)) ^ N * |t| ^ (N + 1) / ((N +
                1).factorial : ℝ))) := by
            gcongr
        _ = 2 * (2 * (lrBranching R q D : ℝ) * |t|) ^ (N + 1) / ((N + 1).factorial : ℝ) := by
            rw [mul_pow, pow_succ, pow_succ]; ring
    have hmain : 2 * (walkCount D L R q A_supp 0 S : ℝ) +
        2 * ∑ m ∈ Finset.range N, ∑ Z ∈ activeNbrs D L R q S,
          (walkCount D L R q A_supp m Z : ℝ) *
            (2 ^ m * |t| ^ (m + 1) / ((m + 1).factorial : ℝ)) * 2 =
        2 * ∑ m ∈ Finset.range (N + 1),
          (walkCount D L R q A_supp m S : ℝ) * (2 * |t|) ^ m / (m.factorial : ℝ) := by
      conv_rhs => rw [Finset.sum_range_succ', add_comm, mul_add]
      congr 1
      · simp
      · congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hwc : (walkCount D L R q A_supp (m + 1) S : ℝ) =
            ∑ Z ∈ activeNbrs D L R q S, (walkCount D L R q A_supp m Z : ℝ) := by
          simp only [walkCount, hS, ↓reduceIte, Nat.cast_sum]
        rw [hwc, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        rw [mul_pow, pow_succ]; ring
    linarith

/-- **Repaired Lemma `lem:LRbounds` (Lieb–Robinson spatial truncation bound)**
(`main.tex:626–632`): for a geometrically local `q`-body (`q ≥ 1`), diameter-`< R` (`R ≥ 2`)
Hamiltonian `H` on `[L]^D`, an observable `A` with `‖A‖ ≤ 1` supported on `A_supp ⊆ Λ`, any
truncation radius `r` with hop count `ℓ = r / (R - 1) ≥ 1`, and any evolution time `t : ℝ`,
`‖A_{H_r}(t) - A_H(t)‖ ≤ |A_supp| * (lrConstant R q D * |t|)^ℓ / ℓ!`. -/
theorem lieb_robinson_bound {R q : ℕ} (hR : 2 ≤ R) (hq : 1 ≤ q)
    (H : LocalHamiltonian D L R q ι) {A : Matrix ι ι ℂ} {A_supp : Finset (Lattice D L)}
    (hAnorm : ‖A‖ ≤ 1) (hsupp : H.IsSupportedOn A A_supp)
    {r : ℕ} (hr : 1 ≤ r / (R - 1)) (t : ℝ) :
    ‖heisenbergEvol (H.truncatedHam r A_supp) A t - heisenbergEvol H.ham A t‖ ≤
      (A_supp.card : ℝ) * (lrConstant R q D * |t|) ^ (r / (R - 1)) /
        ((r / (R - 1)).factorial : ℝ) := by
  set ℓ : ℕ := r / (R - 1)
  have hR1 : 1 ≤ R := by omega
  have hζ_pos : 0 < lrBranching R q D := lrBranching_pos hq
  by_cases hA_empty : A_supp = ∅
  · subst hA_empty
    have hcomm_all : ∀ S : Finset (Lattice D L), A * H.term S = H.term S * A :=
      fun S ↦ (H.isSupportedOn_iff A ∅).mp hsupp S (Finset.disjoint_empty_right S)
    have hcomm_H : H.ham * A = A * H.ham := by
      rw [LocalHamiltonian.ham_eq, Finset.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun S _ ↦ (hcomm_all S).symm
    have hcomm_Hr : H.truncatedHam r ∅ * A = A * H.truncatedHam r ∅ := by
      rw [LocalHamiltonian.truncatedHam_eq, Finset.sum_mul, Matrix.mul_sum]
      exact Finset.sum_congr rfl fun S _ ↦ (hcomm_all S).symm
    rw [heisenbergEvol_eq_of_commute hcomm_Hr, heisenbergEvol_eq_of_commute hcomm_H, sub_self,
      norm_zero]
    simp
  have hA_card : 1 ≤ A_supp.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA_empty)
  by_cases hlarge : (ℓ + 1 : ℝ) < 4 * (lrBranching R q D : ℝ) * |t|
  · have htriv :
        ‖heisenbergEvol (H.truncatedHam r A_supp) A t - heisenbergEvol H.ham A t‖ ≤ 2 := by
      calc
        ‖heisenbergEvol (H.truncatedHam r A_supp) A t - heisenbergEvol H.ham A t‖
          ≤ ‖heisenbergEvol (H.truncatedHam r A_supp) A t‖ + ‖heisenbergEvol H.ham A t‖ :=
            norm_sub_le _ _
        _ = ‖A‖ + ‖A‖ := by
            rw [l2_opNorm_heisenbergEvol (H.isHermitian_truncatedHam r A_supp),
              l2_opNorm_heisenbergEvol H.isHermitian_ham]
        _ ≤ 1 + 1 := add_le_add hAnorm hAnorm
        _ = 2 := by norm_num
    have hfac_le : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by
      exact_mod_cast Nat.factorial_le_pow ℓ
    have h2l : (2 : ℝ) * (ℓ : ℝ) ≤ lrConstant R q D * |t| := by
      rw [lrConstant_eq]; linarith
    have hpow_ge : (2 : ℝ) ≤ (lrConstant R q D * |t|) ^ ℓ / (ℓ.factorial : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        2 * (ℓ.factorial : ℝ) ≤ 2 ^ ℓ * (ℓ : ℝ) ^ ℓ := by
            have h2_le : (2 : ℝ) ≤ 2 ^ ℓ := by
              have : 2 ^ 1 ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hr
              exact_mod_cast this
            exact mul_le_mul h2_le hfac_le (by positivity) (by positivity)
        _ = (2 * (ℓ : ℝ)) ^ ℓ := (mul_pow 2 (ℓ : ℝ) ℓ).symm
        _ ≤ (lrConstant R q D * |t|) ^ ℓ := pow_le_pow_left₀ (by positivity) h2l ℓ
    have hA1 : (1 : ℝ) ≤ (A_supp.card : ℝ) := by exact_mod_cast hA_card
    calc
      ‖heisenbergEvol (H.truncatedHam r A_supp) A t - heisenbergEvol H.ham A t‖
        ≤ 2 := htriv
      _ = 1 * 2 := (one_mul 2).symm
      _ ≤ (A_supp.card : ℝ) * ((lrConstant R q D * |t|) ^ ℓ / (ℓ.factorial : ℝ)) :=
          mul_le_mul hA1 hpow_ge (by norm_num) (by positivity)
      _ = (A_supp.card : ℝ) * (lrConstant R q D * |t|) ^ ℓ / (ℓ.factorial : ℝ) := by ring
  push Not at hlarge
  set H_out : Matrix ι ι ℂ := ∑ S with ¬withinRadius r A_supp S, H.term S
  have hH_split : H.ham = H.truncatedHam r A_supp + H_out := by
    rw [LocalHamiltonian.ham_eq, LocalHamiltonian.truncatedHam_eq]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (withinRadius r A_supp) H.term).symm
  set outsideActive := (activeSets D L R q).filter fun S ↦ ¬withinRadius r A_supp S
  have hH_out_eq : H_out = ∑ S ∈ outsideActive, H.term S := by
    symm
    refine Finset.sum_subset (fun S hS ↦ ?_) (fun S hS hnot ↦ ?_)
    · simp only [outsideActive, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      exact hS.2
    · simp only [outsideActive, activeSets, Finset.mem_filter, Finset.mem_univ, true_and,
        not_and] at hS hnot
      by_cases hcard : S.card ≤ q
      · have hdiam : R ≤ setDiam S := by
          by_contra hlt; exact hnot ⟨hcard, Nat.lt_of_not_ge hlt⟩ hS
        exact H.eq_zero_of_diam_ge S hdiam
      · exact H.eq_zero_of_card_gt S (Nat.lt_of_not_ge hcard)
  let sgn : ℝ := if 0 ≤ t then 1 else -1
  have hsgn_abs : sgn * |t| = t := by
    simp only [sgn]; split_ifs with ht
    · rw [abs_of_nonneg ht, one_mul]
    · rw [abs_of_neg (lt_of_not_ge ht)]; ring
  have hduhamel : ‖heisenbergEvol (H.truncatedHam r A_supp) A t - heisenbergEvol H.ham A t‖ ≤
      ∑ S ∈ outsideActive, ∫ u in (0 : ℝ)..|t|,
        ‖heisenbergEvol H.ham A (sgn * u) * H.term S -
          H.term S * heisenbergEvol H.ham A (sgn * u)‖ := by
    let F : ℝ → Matrix ι ι ℂ := fun u ↦
      timeEvolution (H.truncatedHam r A_supp) (-u) * heisenbergEvol H.ham A u *
        timeEvolution (H.truncatedHam r A_supp) u
    have hF_deriv : ∀ u : ℝ, HasDerivAt F
        (Complex.I • (timeEvolution (H.truncatedHam r A_supp) (-u) *
          (H_out * heisenbergEvol H.ham A u - heisenbergEvol H.ham A u * H_out) *
          timeEvolution (H.truncatedHam r A_supp) u)) u :=
      fun u ↦ interaction_picture_hasDerivAt hH_split A u
    let Fs : ℝ → Matrix ι ι ℂ := fun u ↦ F (sgn * u)
    have hFs_deriv : ∀ u : ℝ, HasDerivAt Fs
        (sgn • (Complex.I • (timeEvolution (H.truncatedHam r A_supp) (-(sgn * u)) *
          (H_out * heisenbergEvol H.ham A (sgn * u) - heisenbergEvol H.ham A (sgn * u) * H_out) *
          timeEvolution (H.truncatedHam r A_supp) (sgn * u)))) u := fun u ↦
      (hF_deriv (sgn * u)).scomp u (by simpa using (hasDerivAt_id u).const_mul sgn)
    have hFs_cont : Continuous (fun u : ℝ ↦
        sgn • (Complex.I • (timeEvolution (H.truncatedHam r A_supp) (-(sgn * u)) *
          (H_out * heisenbergEvol H.ham A (sgn * u) - heisenbergEvol H.ham A (sgn * u) * H_out) *
          timeEvolution (H.truncatedHam r A_supp) (sgn * u)))) := by
      have hc1 : Continuous (fun u : ℝ ↦ timeEvolution (H.truncatedHam r A_supp) (-(sgn * u))) :=
        (continuous_timeEvolution (H.truncatedHam r A_supp)).comp
          ((continuous_const (y := sgn)).mul continuous_id).neg
      have hc2 : Continuous (fun u : ℝ ↦ heisenbergEvol H.ham A (sgn * u)) :=
        (continuous_heisenbergEvol H.ham A).comp ((continuous_const (y := sgn)).mul continuous_id)
      have hc3 : Continuous (fun u : ℝ ↦ timeEvolution (H.truncatedHam r A_supp) (sgn * u)) :=
        (continuous_timeEvolution (H.truncatedHam r A_supp)).comp
          ((continuous_const (y := sgn)).mul continuous_id)
      exact (continuous_const (y := sgn)).smul
        ((continuous_const (y := Complex.I)).smul
          ((hc1.mul (((continuous_const (y := H_out)).mul hc2).sub
            (hc2.mul (continuous_const (y := H_out))))).mul hc3))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := |t|)
      (fun u _ ↦ hFs_deriv u) (hFs_cont.intervalIntegrable 0 |t|)
    have hnorm_eq : ‖heisenbergEvol (H.truncatedHam r A_supp) A t - heisenbergEvol H.ham A t‖ =
        ‖Fs |t| - Fs 0‖ := by
      have hconj : timeEvolution (H.truncatedHam r A_supp) (-t) *
          (heisenbergEvol H.ham A t - heisenbergEvol (H.truncatedHam r A_supp) A t) *
          timeEvolution (H.truncatedHam r A_supp) t = Fs |t| - Fs 0 := by
        simp only [Fs, F, hsgn_abs, mul_zero, neg_zero, timeEvolution_zero,
          Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, heisenbergEvol_eq_mul]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (timeEvolution (H.truncatedHam r A_supp) (-t))
            (timeEvolution (H.truncatedHam r A_supp) t),
          timeEvolution_neg_mul, Matrix.one_mul, Matrix.mul_one]
      rw [norm_sub_rev, ← hconj,
        l2_opNorm_mul_unitary
          (timeEvolution_mem_unitaryGroup (H.isHermitian_truncatedHam r A_supp) t),
        l2_opNorm_unitary_mul
          (timeEvolution_mem_unitaryGroup (H.isHermitian_truncatedHam r A_supp) (-t))]
    rw [hnorm_eq, ← hftc]
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := |t|)
      (μ := volume)
      (f := fun u : ℝ ↦
        sgn • (Complex.I • (timeEvolution (H.truncatedHam r A_supp) (-(sgn * u)) *
          (H_out * heisenbergEvol H.ham A (sgn * u) - heisenbergEvol H.ham A (sgn * u) * H_out) *
          timeEvolution (H.truncatedHam r A_supp) (sgn * u)))) (abs_nonneg t)
    have hpt : ∀ u : ℝ,
        ‖sgn • (Complex.I • (timeEvolution (H.truncatedHam r A_supp) (-(sgn * u)) *
          (H_out * heisenbergEvol H.ham A (sgn * u) - heisenbergEvol H.ham A (sgn * u) * H_out) *
          timeEvolution (H.truncatedHam r A_supp) (sgn * u)))‖ ≤
        ∑ S ∈ outsideActive,
          ‖heisenbergEvol H.ham A (sgn * u) * H.term S -
            H.term S * heisenbergEvol H.ham A (sgn * u)‖ := by
      intro u
      have hsgn1 : ‖sgn‖ = 1 := by simp only [sgn]; split_ifs <;> norm_num
      rw [norm_smul, hsgn1, one_mul, norm_smul, Complex.norm_I, one_mul,
        l2_opNorm_mul_unitary
          (timeEvolution_mem_unitaryGroup (H.isHermitian_truncatedHam r A_supp) _),
        l2_opNorm_unitary_mul
          (timeEvolution_mem_unitaryGroup (H.isHermitian_truncatedHam r A_supp) _),
        hH_out_eq, Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
      rw [norm_sub_rev]
    have hint_S : ∀ S ∈ outsideActive,
        IntervalIntegrable (fun u : ℝ ↦
          ‖heisenbergEvol H.ham A (sgn * u) * H.term S -
            H.term S * heisenbergEvol H.ham A (sgn * u)‖) volume 0 |t| := fun S _ ↦ by
      have hc : Continuous (fun u : ℝ ↦ heisenbergEvol H.ham A (sgn * u)) :=
        (continuous_heisenbergEvol H.ham A).comp ((continuous_const (y := sgn)).mul continuous_id)
      exact ((hc.mul continuous_const).sub
        (continuous_const.mul hc)).norm.intervalIntegrable 0 |t|
    have hc_out_sum : Continuous (fun u : ℝ ↦ ∑ S ∈ outsideActive,
        ‖heisenbergEvol H.ham A (sgn * u) * H.term S -
          H.term S * heisenbergEvol H.ham A (sgn * u)‖) := by
      refine continuous_finset_sum_real _ fun S _ ↦ ?_
      have hc : Continuous (fun u : ℝ ↦ heisenbergEvol H.ham A (sgn * u)) :=
        (continuous_heisenbergEvol H.ham A).comp ((continuous_const (y := sgn)).mul continuous_id)
      exact ((hc.mul continuous_const).sub (continuous_const.mul hc)).norm
    refine hnorm_le.trans ?_
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (abs_nonneg t)
      (hFs_cont.norm.intervalIntegrable 0 |t|)
      (hc_out_sum.intervalIntegrable 0 |t|) (fun u _ ↦ hpt u)
    exact hmono.trans_eq (intervalIntegral_finset_sum hint_S)
  have hN_bound : ∀ N : ℕ, ℓ ≤ N →
      ∑ S ∈ outsideActive, ∫ u in (0 : ℝ)..|t|,
          ‖heisenbergEvol H.ham A (sgn * u) * H.term S -
            H.term S * heisenbergEvol H.ham A (sgn * u)‖ ≤
        (A_supp.card : ℝ) * (2 * (lrBranching R q D : ℝ) * |t|) ^ ℓ / (ℓ.factorial : ℝ) +
        (outsideActive.card : ℝ) *
          (2 * (2 * (lrBranching R q D : ℝ)) ^ N * |t| ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
    intro N hℓN
    have hS_le : ∀ S ∈ outsideActive,
        ∫ u in (0 : ℝ)..|t|,
          ‖heisenbergEvol H.ham A (sgn * u) * H.term S -
            H.term S * heisenbergEvol H.ham A (sgn * u)‖ ≤
        (∑ m ∈ Finset.Ico ℓ N,
          (walkCount D L R q A_supp m S : ℝ) * (2 * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ)) +
        2 * (2 * (lrBranching R q D : ℝ)) ^ N * |t| ^ (N + 1) / ((N + 1).factorial : ℝ) := by
      intro S hS
      have hS_act : S ∈ activeSets D L R q := (Finset.mem_filter.mp hS).1
      have hS_out : ¬withinRadius r A_supp S := (Finset.mem_filter.mp hS).2
      have hc_lhs : Continuous (fun u : ℝ ↦
          ‖heisenbergEvol H.ham A (sgn * u) * H.term S -
            H.term S * heisenbergEvol H.ham A (sgn * u)‖) := by
        have hc : Continuous (fun u : ℝ ↦ heisenbergEvol H.ham A (sgn * u)) :=
          (continuous_heisenbergEvol H.ham A).comp ((continuous_const (y := sgn)).mul continuous_id)
        exact ((hc.mul continuous_const).sub (continuous_const.mul hc)).norm
      have hpt_le : ∀ u ∈ Set.Icc (0 : ℝ) |t|,
          ‖heisenbergEvol H.ham A (sgn * u) * H.term S -
            H.term S * heisenbergEvol H.ham A (sgn * u)‖ ≤
          (∑ m ∈ Finset.Ico ℓ N,
            2 * (walkCount D L R q A_supp m S : ℝ) * (2 ^ m / (m.factorial : ℝ)) * u ^ m) +
          2 * (2 * (lrBranching R q D : ℝ)) ^ N / (N.factorial : ℝ) * u ^ N := by
        intro u hu
        have hu_abs : |sgn * u| = u := by
          rw [abs_mul, show |sgn| = 1 by simp only [sgn]; split_ifs <;> norm_num, one_mul,
            abs_of_nonneg hu.1]
        have hcb := commutator_iterated_bound hR1 H hAnorm hsupp N S hS_act (sgn * u)
        rw [hu_abs] at hcb
        refine hcb.trans_eq ?_
        have hzero_small : ∀ m < ℓ, walkCount D L R q A_supp m S = 0 := by
          intro m hm
          by_contra hne
          have hpos : 0 < walkCount D L R q A_supp m S := Nat.pos_of_ne_zero hne
          have hrad := (withinRadius_iff _ _ _).mp
            (withinRadius_of_walkCount_pos hR1 A_supp m S hpos)
          have hle_r : (m + 1) * (R - 1) ≤ r := by
            have h1 : m + 1 ≤ r / (R - 1) := by omega
            calc
              (m + 1) * (R - 1) ≤ (r / (R - 1)) * (R - 1) := Nat.mul_le_mul_right _ h1
              _ ≤ r := Nat.div_mul_le_self r (R - 1)
          exact hS_out ((withinRadius_iff _ _ _).mpr fun x hx ↦
            let ⟨y, hy, hd⟩ := hrad x hx; ⟨y, hy, hd.trans hle_r⟩)
        have hsum_eq : ∑ m ∈ Finset.range N,
            (walkCount D L R q A_supp m S : ℝ) * (2 * u) ^ m / (m.factorial : ℝ) =
            ∑ m ∈ Finset.Ico ℓ N,
              (walkCount D L R q A_supp m S : ℝ) * (2 * u) ^ m / (m.factorial : ℝ) := by
          symm
          refine Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
            fun m hm hnot ↦ ?_
          have hml : m < ℓ := by
            rw [Finset.mem_range] at hm
            rw [Finset.mem_Ico] at hnot
            omega
          simp [hzero_small m hml]
        rw [hsum_eq, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_pow]; ring
        · rw [mul_pow]; ring
      have hc_rhs : Continuous (fun u : ℝ ↦
          (∑ m ∈ Finset.Ico ℓ N,
            2 * (walkCount D L R q A_supp m S : ℝ) * (2 ^ m / (m.factorial : ℝ)) * u ^ m) +
          2 * (2 * (lrBranching R q D : ℝ)) ^ N / (N.factorial : ℝ) * u ^ N) := by fun_prop
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (abs_nonneg t)
        (hc_lhs.intervalIntegrable 0 |t|) (hc_rhs.intervalIntegrable 0 |t|) hpt_le
      refine hmono.trans_eq ?_
      rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) 0 |t|)
          (Continuous.intervalIntegrable (by fun_prop) 0 |t|),
        intervalIntegral_finset_sum (fun m _ ↦
          Continuous.intervalIntegrable (by fun_prop) 0 |t|)]
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_zero,
          Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hm1, hmf]
        rw [pow_succ]; ring
      · rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_zero,
          Nat.factorial_succ, Nat.cast_mul]
        have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hNf : (N.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hN1, hNf]
    have hsum := Finset.sum_le_sum hS_le
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    gcongr
    have hterm_m : ∀ m ∈ Finset.Ico ℓ N,
        ∑ S ∈ outsideActive,
          (walkCount D L R q A_supp m S : ℝ) * (2 * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
        (A_supp.card : ℝ) *
          ((2 * (lrBranching R q D : ℝ) * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      intro m _
      have hwc_le : ∑ S ∈ outsideActive, (walkCount D L R q A_supp m S : ℝ) ≤
          (A_supp.card : ℝ) * (siteDegreeBound R D : ℝ) * (lrBranching R q D : ℝ) ^ m := by
        have hsub : ∑ S ∈ outsideActive, walkCount D L R q A_supp m S ≤
            ∑ S ∈ activeSets D L R q, walkCount D L R q A_supp m S :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have htot := hsub.trans (sum_walkCount_le hR1 A_supp m)
        exact_mod_cast htot
      have hZ_div : (siteDegreeBound R D : ℝ) ≤ (lrBranching R q D : ℝ) := by
        rw [lrBranching_eq]
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hsd : (0 : ℝ) ≤ (siteDegreeBound R D : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith
      calc
        ∑ S ∈ outsideActive,
            (walkCount D L R q A_supp m S : ℝ) * (2 * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ)
          = (∑ S ∈ outsideActive, (walkCount D L R q A_supp m S : ℝ)) *
              ((2 * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ((A_supp.card : ℝ) * (siteDegreeBound R D : ℝ) * (lrBranching R q D : ℝ) ^ m) *
              ((2 * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hwc_le (by positivity)
        _ ≤ ((A_supp.card : ℝ) * (lrBranching R q D : ℝ) * (lrBranching R q D : ℝ) ^ m) *
              ((2 * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by gcongr
        _ = (A_supp.card : ℝ) *
              ((2 * (lrBranching R q D : ℝ) * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
              rw [mul_pow, mul_pow, pow_succ']; ring
    set x : ℝ := 2 * (lrBranching R q D : ℝ) * |t|
    have hx_le : 2 * x ≤ (ℓ + 1 : ℝ) := by simp only [x]; linarith
    have hx_nn : 0 ≤ x := by positivity
    have hgeom_step : ∀ k : ℕ,
        x ^ (ℓ + 1 + k) / ((ℓ + 1 + k).factorial : ℝ) ≤
          (x ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        have hstep1 : x ^ (ℓ + 1 + (j + 1)) / ((ℓ + 1 + (j + 1)).factorial : ℝ) =
            (x ^ (ℓ + 1 + j) / ((ℓ + 1 + j).factorial : ℝ)) *
              (x / ((ℓ + 1 + j + 1 : ℕ) : ℝ)) := by
          have ha : ℓ + 1 + (j + 1) = (ℓ + 1 + j) + 1 := by omega
          rw [ha, pow_succ, Nat.factorial_succ, Nat.cast_mul]
          have h1 : ((ℓ + 1 + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : ((ℓ + 1 + j).factorial : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2]
        have hratio : x / ((ℓ + 1 + j + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hge : (ℓ + 1 : ℝ) ≤ ((ℓ + 1 + j + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : ℓ + 1 ≤ ℓ + 1 + j + 1)
          linarith
        rw [hstep1, pow_succ]
        calc
          (x ^ (ℓ + 1 + j) / ((ℓ + 1 + j).factorial : ℝ)) * (x / ((ℓ + 1 + j + 1 : ℕ) : ℝ))
            ≤ ((x ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) :=
              mul_le_mul ih hratio (by positivity) (by positivity)
          _ = (x ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ)) := by ring
    have hgeom_sum : ∑ k ∈ Finset.range (N - ℓ), (1 / 2 : ℝ) ^ k ≤ 2 := by
      have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (N - ℓ)
      rw [h]
      have hrew : ((1 / 2 : ℝ) ^ (N - ℓ) - 1) / (1 / 2 - 1) =
          2 * (1 - (1 / 2 : ℝ) ^ (N - ℓ)) := by ring
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - ℓ) := by positivity
      linarith
    calc
      ∑ m ∈ Finset.Ico ℓ N, ∑ S ∈ outsideActive,
          (walkCount D L R q A_supp m S : ℝ) * (2 * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ)
        ≤ ∑ m ∈ Finset.Ico ℓ N, (A_supp.card : ℝ) * (x ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
          Finset.sum_le_sum hterm_m
      _ = (A_supp.card : ℝ) * ∑ m ∈ Finset.Ico ℓ N, x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          rw [← Finset.mul_sum]
      _ = (A_supp.card : ℝ) * ∑ k ∈ Finset.range (N - ℓ),
            x ^ (ℓ + 1 + k) / ((ℓ + 1 + k).factorial : ℝ) := by
          congr 1
          refine Finset.sum_bij (fun m _ ↦ m - ℓ) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
          · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Ico] at hm₁ hm₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨ℓ + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; rw [Finset.mem_Ico] at hm
            have heq : m + 1 = ℓ + 1 + (m - ℓ) := by omega
            rw [heq]
      _ ≤ (A_supp.card : ℝ) * ∑ k ∈ Finset.range (N - ℓ),
            (x ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
          gcongr with k _; exact hgeom_step k
      _ = (A_supp.card : ℝ) * ((x ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) *
            ∑ k ∈ Finset.range (N - ℓ), (1 / 2 : ℝ) ^ k) := by rw [← Finset.mul_sum]
      _ ≤ (A_supp.card : ℝ) * ((x ^ (ℓ + 1) / ((ℓ + 1).factorial : ℝ)) * 2) := by
          gcongr
      _ ≤ (A_supp.card : ℝ) * (x ^ ℓ / (ℓ.factorial : ℝ)) := by
          gcongr
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
          have hdiv : x ^ ℓ * x / (((ℓ + 1 : ℕ) : ℝ) * (ℓ.factorial : ℝ)) * 2 =
              (x ^ ℓ / (ℓ.factorial : ℝ)) * (2 * x / ((ℓ + 1 : ℕ) : ℝ)) := by
            have h1 : ((ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have h2 : (ℓ.factorial : ℝ) ≠ 0 := by positivity
            field_simp [h1, h2]
          rw [hdiv]
          have hle1 : 2 * x / ((ℓ + 1 : ℕ) : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast hx_le
          calc
            (x ^ ℓ / (ℓ.factorial : ℝ)) * (2 * x / ((ℓ + 1 : ℕ) : ℝ))
              ≤ (x ^ ℓ / (ℓ.factorial : ℝ)) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = x ^ ℓ / (ℓ.factorial : ℝ) := mul_one _
      _ = (A_supp.card : ℝ) * x ^ ℓ / (ℓ.factorial : ℝ) := by ring
  have hrem_tend : Filter.Tendsto (fun N : ℕ ↦
      (A_supp.card : ℝ) * (2 * (lrBranching R q D : ℝ) * |t|) ^ ℓ / (ℓ.factorial : ℝ) +
      (outsideActive.card : ℝ) *
        (2 * (2 * (lrBranching R q D : ℝ)) ^ N * |t| ^ (N + 1) / ((N + 1).factorial : ℝ)))
      Filter.atTop
      (nhds ((A_supp.card : ℝ) * (2 * (lrBranching R q D : ℝ) * |t|) ^ ℓ / (ℓ.factorial : ℝ))) := by
    have h0 : Filter.Tendsto (fun N : ℕ ↦
        (2 * (lrBranching R q D : ℝ) * |t|) ^ (N + 1) / ((N + 1).factorial : ℝ))
        Filter.atTop (nhds 0) :=
      (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * (lrBranching R q D : ℝ) * |t|)).comp
        (Filter.tendsto_add_atTop_nat 1)
    have hrew : ∀ N : ℕ,
        (outsideActive.card : ℝ) *
          (2 * (2 * (lrBranching R q D : ℝ)) ^ N * |t| ^ (N + 1) / ((N + 1).factorial : ℝ)) =
        ((outsideActive.card : ℝ) / (lrBranching R q D : ℝ)) *
          ((2 * (lrBranching R q D : ℝ) * |t|) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
      intro N
      have hne : (lrBranching R q D : ℝ) ≠ 0 := by positivity
      have hpow : (2 * (lrBranching R q D : ℝ) * |t|) ^ (N + 1) =
          (2 * (lrBranching R q D : ℝ)) ^ N * (2 * (lrBranching R q D : ℝ)) * |t| ^ (N + 1) := by
        rw [mul_pow, pow_succ]
      rw [hpow]
      field_simp [hne]
    simp_rw [hrew]
    have hprod := h0.const_mul ((outsideActive.card : ℝ) / (lrBranching R q D : ℝ))
    rw [mul_zero] at hprod
    simpa using tendsto_const_nhds.add hprod
  have hsum_le : ∑ S ∈ outsideActive, ∫ u in (0 : ℝ)..|t|,
      ‖heisenbergEvol H.ham A (sgn * u) * H.term S -
        H.term S * heisenbergEvol H.ham A (sgn * u)‖ ≤
      (A_supp.card : ℝ) * (2 * (lrBranching R q D : ℝ) * |t|) ^ ℓ / (ℓ.factorial : ℝ) :=
    ge_of_tendsto hrem_tend (Filter.eventually_ge_atTop ℓ |>.mono fun N hN ↦ hN_bound N hN)
  refine (hduhamel.trans hsum_le).trans ?_
  have h2le8 : 2 * (lrBranching R q D : ℝ) * |t| ≤ lrConstant R q D * |t| := by
    rw [lrConstant_eq]
    nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) (lrBranching R q D)]
  gcongr

/-- **Nearest-neighbor specialization of Lemma `lem:LRbounds` (`R = 2`)**: for nearest-neighbor
interactions (`setDiam S < 2`, i.e. `setDiam S ≤ 1`), the hop count `r / (2 - 1) = r` recovers
the literal exponent `r` for every `r ≥ 1`. -/
theorem lieb_robinson_bound_nearest_neighbor {q : ℕ} (hq : 1 ≤ q)
    (H : LocalHamiltonian D L 2 q ι) {A : Matrix ι ι ℂ} {A_supp : Finset (Lattice D L)}
    (hAnorm : ‖A‖ ≤ 1) (hsupp : H.IsSupportedOn A A_supp)
    {r : ℕ} (hr : 1 ≤ r) (t : ℝ) :
    ‖heisenbergEvol (H.truncatedHam r A_supp) A t - heisenbergEvol H.ham A t‖ ≤
      (A_supp.card : ℝ) * (lrConstant 2 q D * |t|) ^ r / (r.factorial : ℝ) := by
  simpa using lieb_robinson_bound (le_refl 2) hq H hAnorm hsupp (by simpa using hr) t

/-- **Lemma `lem:space_truncation_approx` (Space-truncation approximation)**
(`main.tex:639–644`): for a geometrically local Hamiltonian `H` (`R ≥ 2, q ≥ 1`), an observable `A`
with `‖A‖ ≤ 1` supported on `A_supp`, a nonnegative integrable filter `f` with
`(2π)^{-1/2} ∫ f(t) dt = 1`, truncation time `T ≥ 0`, and radius `r` with `ℓ = r / (R - 1) ≥ 1`,
`‖Â_{f,r,T} - Â_{f,T}‖ ≤ |A_supp| * (lrConstant R q D * T)^ℓ / ℓ!`. -/
theorem space_truncation_approximation {R q : ℕ} (hR : 2 ≤ R) (hq : 1 ≤ q)
    (H : LocalHamiltonian D L R q ι) {A : Matrix ι ι ℂ} {A_supp : Finset (Lattice D L)}
    (hAnorm : ‖A‖ ≤ 1) (hsupp : H.IsSupportedOn A A_supp)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_int : Integrable f)
    (hf_nn : ∀ t : ℝ, 0 ≤ f t)
    (hf_norm : (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t : ℝ, f t = 1)
    {T : ℝ} (hT : 0 ≤ T) {r : ℕ} (hr : 1 ≤ r / (R - 1)) :
    ‖truncatedFilteredOp (H.truncatedHam r A_supp) A (fun t ↦ (f t : ℂ)) T -
      truncatedFilteredOp H.ham A (fun t ↦ (f t : ℂ)) T‖ ≤
      (A_supp.card : ℝ) * (lrConstant R q D * T) ^ (r / (R - 1)) /
        ((r / (R - 1)).factorial : ℝ) := by
  set ℓ : ℕ := r / (R - 1)
  have hle : -T ≤ T := by linarith
  have hc1 : Continuous (fun t : ℝ ↦
      (f t : ℂ) • heisenbergEvol (H.truncatedHam r A_supp) A t) :=
    (Complex.continuous_ofReal.comp hf_cont).smul (continuous_heisenbergEvol _ _)
  have hc2 : Continuous (fun t : ℝ ↦ (f t : ℂ) • heisenbergEvol H.ham A t) :=
    (Complex.continuous_ofReal.comp hf_cont).smul (continuous_heisenbergEvol _ _)
  rw [truncatedFilteredOp_eq_integral, truncatedFilteredOp_eq_integral, ← smul_sub,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable (-T) T) (hc2.intervalIntegrable (-T) T),
    norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t : ℝ ↦
      (f t : ℂ) • heisenbergEvol (H.truncatedHam r A_supp) A t -
        (f t : ℂ) • heisenbergEvol H.ham A t) hle
  set B : ℝ := (A_supp.card : ℝ) * (lrConstant R q D * T) ^ ℓ / (ℓ.factorial : ℝ)
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖(f t : ℂ) • heisenbergEvol (H.truncatedHam r A_supp) A t -
        (f t : ℂ) • heisenbergEvol H.ham A t‖ ≤ B * f t := by
    intro t ht
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hf_nn t), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hf_nn t)
    have hlr := lieb_robinson_bound hR hq H hAnorm hsupp hr t
    have habs : |t| ≤ T := abs_le.mpr ht
    refine hlr.trans ?_
    have hlr_nn : 0 ≤ lrConstant R q D := (lrConstant_pos hq).le
    simp only [B, ℓ]
    gcongr
  have hint_le : ∫ t in -T..T, f t ≤ ∫ t : ℝ, f t := by
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  calc
    (Real.sqrt (2 * Real.pi))⁻¹ *
        ‖∫ t in -T..T,
          ((f t : ℂ) • heisenbergEvol (H.truncatedHam r A_supp) A t -
            (f t : ℂ) • heisenbergEvol H.ham A t)‖
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ t in -T..T,
            ‖(f t : ℂ) • heisenbergEvol (H.truncatedHam r A_supp) A t -
              (f t : ℂ) • heisenbergEvol H.ham A t‖ :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in -T..T, B * f t := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        exact intervalIntegral.integral_mono_on hle
          ((hc1.sub hc2).norm.intervalIntegrable (-T) T)
          ((continuous_const.mul hf_cont).intervalIntegrable (-T) T) hpt
    _ = B * ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in -T..T, f t) := by
        rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ B * ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ t : ℝ, f t) := by
        have hB_nn : 0 ≤ B := by
          have := (lrConstant_pos (R := R) (D := D) hq).le
          positivity
        gcongr
    _ = B := by rw [hf_norm, mul_one]

end RepairedLiebRobinson

end Papers.arxiv_2512_10247
