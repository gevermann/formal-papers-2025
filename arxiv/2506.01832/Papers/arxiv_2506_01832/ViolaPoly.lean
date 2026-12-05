module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.SmallBiasModP
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viola's theorem (`lem:viola-d`), `cor:N_p-fool-polynomial`, and mod-`p` conditioning

Building on the `ZMod p` small-bias generators and directional derivative degree-drop lemma in
`SmallBiasModP.lean`, this module proves unconditionally under standard Lean axioms:

* `viola_sum_char_bias_list` and `viola_sum_char_bias`: Viola (2009, Theorem 1) showing that the
  sum of `d` independent `δ`-biased distributions on `Fin n → ZMod p` fools `ω_p(f(x))` for every
  polynomial `f` of total degree `≤ d` with error `≤ 4 * δ^(1 / 2^(d - 1))`.
* `lem_viola_d_list` and `lem_viola_d` (`lem:viola-d`): lifts character fooling via Parseval to
  total variation distance on `k`-tuples of degree-`≤ d` polynomials over `ZMod p`.
* `projModPToBits`, `map_projModPToBits_uniformModP`, `cor_Np_fool_polynomial_list`, and
  `cor_Np_fool_polynomial` (`cor:N_p-fool-polynomial`): projecting `ZMod p` to `Bool` via
  `x ↦ decide (x = 1)` turns uniform `ZMod p` into `biasedNoise n p` (`N_p`) and degree-`d`
  Boolean polynomials into degree-`((p - 1) * d)` polynomials over `ZMod p`.
* `smallBiasModP_conditioning`: conditioning a `δ`-biased distribution on `Fin n → ZMod p` on a
  subset `S` of coordinates preserves `(p^(#S + 1) * δ)`-bias on `Sᶜ`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.Probability Finset MvPolynomial
open scoped BigOperators Cslib.Probability.PMF

/-- Total degree of a finite sum of multivariate polynomials is bounded by the max degree. -/
private theorem totalDegree_finset_sum_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **Viola (2009) Theorem 1 (Character-bias induction, heterogeneous list form)** over any prime
field `ZMod p`: if `Ds` is a list of `d ≥ 1` distributions on `Fin n → ZMod p`, each `δ`-biased
(`0 ≤ δ ≤ 1`), then their independent sum `S = pmfSumModPList Ds` fools any degree-`≤ d`
polynomial `f : MvPolynomial (Fin n) (ZMod p)` in character bias with error
`≤ 4 * δ ^ (1 / 2 ^ (d - 1))`. -/
theorem viola_sum_char_bias_list {p n : ℕ} [Fact p.Prime] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ (d : ℕ), 1 ≤ d →
      ∀ (Ds : List (PMF (Fin n → ZMod p))), Ds.length = d →
        (∀ D ∈ Ds, IsSmallBiasModP δ D) →
        ∀ f : MvPolynomial (Fin n) (ZMod p), f.totalDegree ≤ d →
          ‖(∑ x : Fin n → ZMod p, (pmfSumModPList Ds x).toReal • omegaP (MvPolynomial.eval x f)) -
            (∑ u : Fin n → ZMod p,
              (uniformModP p n u).toReal • omegaP (MvPolynomial.eval u f))‖ ≤
            4 * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ))) := by
  classical
  let epsRec : ℕ → ℝ := fun k => Nat.rec δ (fun _ prev => 2 * Real.sqrt prev) k
  have heps_nn : ∀ k : ℕ, 0 ≤ epsRec k := by
    intro k; induction k with
    | zero => exact hδ0
    | succ k _ => dsimp [epsRec]; positivity
  have heps_ge_δ : ∀ k : ℕ, δ ≤ epsRec k := by
    intro k; induction k with
    | zero => exact le_rfl
    | succ k ih =>
      dsimp [epsRec]
      have hsq : δ ≤ Real.sqrt δ := by
        refine Real.le_sqrt_of_sq_le ?_; nlinarith
      have hle : Real.sqrt δ ≤ Real.sqrt (epsRec k) := Real.sqrt_le_sqrt ih
      linarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have heps_main : ∀ d : ℕ, 1 ≤ d →
      ∀ (Ds : List (PMF (Fin n → ZMod p))), Ds.length = d →
        (∀ D ∈ Ds, IsSmallBiasModP δ D) →
        ∀ f : MvPolynomial (Fin n) (ZMod p), f.totalDegree ≤ d →
          ‖(∑ x : Fin n → ZMod p, (pmfSumModPList Ds x).toReal • omegaP (MvPolynomial.eval x f)) -
            (∑ u : Fin n → ZMod p,
              (uniformModP p n u).toReal • omegaP (MvPolynomial.eval u f))‖ ≤
            epsRec (d - 1) := by
    intro d
    induction d with
    | zero => intro h; omega
    | succ d ih =>
      intro _ Ds hlen hDs f hf
      cases d with
      | zero =>
        change ‖(∑ x : Fin n → ZMod p,
              (pmfSumModPList Ds x).toReal • omegaP (MvPolynomial.eval x f)) -
            (∑ u : Fin n → ZMod p,
              (uniformModP p n u).toReal • omegaP (MvPolynomial.eval u f))‖ ≤ δ
        rcases Ds with _ | ⟨D, Ds'⟩
        · simp at hlen
        cases Ds' with
        | cons _ _ => simp at hlen
        | nil =>
        have hD : IsSmallBiasModP δ D := hDs D List.mem_cons_self
        have hpmf1 : pmfSumModPList [D] = D := by
          ext z
          simp only [pmfSumModPList_nil, pmfSumModPList_cons, pmfAddModP_eq_bind, PMF.bind_apply,
            PMF.pure_apply, PMF.map_apply,
            tsum_fintype]
          rw [Finset.sum_eq_single (0 : Fin n → ZMod p)]
          · simp only [↓reduceIte, one_mul, zero_add]
            rw [Finset.sum_eq_single z]
            · simp
            · intro y _ hy; simp [Ne.symm hy]
            · intro h; exact absurd (Finset.mem_univ z) h
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hpmf1]
        let c₀ : ZMod p := f.coeff 0
        let a : Fin n → ZMod p := fun i => f.coeff (Finsupp.single i 1)
        have haff : ∀ x : Fin n → ZMod p, MvPolynomial.eval x f = c₀ + ∑ i : Fin n, a i * x i := by
          intro x
          conv_lhs => rw [f.as_sum]
          rw [MvPolynomial.eval_sum]
          have hsupp : f.support ⊆
              insert (0 : Fin n →₀ ℕ) (Finset.univ.image fun i : Fin n => Finsupp.single i 1) := by
            intro m hm
            have hdeg : (m.sum fun _ e => e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hf
            by_cases hm0 : m = 0
            · exact Finset.mem_insert_self _ _ |> fun h => hm0 ▸ h
            · apply Finset.mem_insert_of_mem
              have hex : ∃ i : Fin n, 0 < m i := by
                by_contra hall; push Not at hall
                exact hm0 (Finsupp.ext fun i => Nat.le_zero.mp (hall i))
              obtain ⟨i, hi⟩ := hex
              refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
              have hsum_m : (m.sum fun _ e => e) = ∑ j : Fin n, m j :=
                Finsupp.sum_fintype _ _ (fun _ => rfl)
              have hmi1 : m i = 1 := by
                have hle1 : m i ≤ ∑ j : Fin n, m j :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                omega
              ext j
              by_cases hji : j = i
              · subst hji; simp [hmi1]
              · have h0 : m j = 0 := by
                  have hpair : m i + m j ≤ ∑ k : Fin n, m k := by
                    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
                    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => m k) hsub
                      (fun _ _ _ => Nat.zero_le _)
                    rwa [Finset.sum_pair (Ne.symm hji)] at h
                  omega
                rw [h0, Finsupp.single_apply]
                simp only [Ne.symm hji, ↓reduceIte]
          rw [Finset.sum_subset hsupp (fun m _ hm => by
            simp [MvPolynomial.notMem_support_iff.mp hm])]
          rw [Finset.sum_insert (by
            intro h
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
            have := congrArg (fun g : Fin n →₀ ℕ => g i) hi
            simp at this)]
          simp only [MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one, c₀]
          congr 1
          rw [Finset.sum_image (fun i _ j _ h => by
            have := congrArg (fun g : Fin n →₀ ℕ => g i) h
            by_contra hne
            rw [Finsupp.single_eq_same, Finsupp.single_apply] at this
            simp only [Ne.symm hne, ↓reduceIte] at this
            omega)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [a, Finsupp.prod_single_index, mul_comm]
        have hfactor : ∀ X : PMF (Fin n → ZMod p),
            ∑ x : Fin n → ZMod p, (X x).toReal • omegaP (MvPolynomial.eval x f) =
              omegaP c₀ * ∑ x : Fin n → ZMod p, (X x).toReal • omegaP (∑ i : Fin n, a i * x i) := by
          intro X
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [haff x, omegaP_add, Complex.real_smul, Complex.real_smul]; ring
        rw [hfactor D, hfactor (uniformModP p n), ← mul_sub, norm_mul, norm_omegaP, one_mul]
        by_cases ha0 : a = 0
        · rw [ha0]
          have h1 : ∀ X : PMF (Fin n → ZMod p),
              ∑ x : Fin n → ZMod p,
                (X x).toReal • omegaP (∑ i : Fin n, (0 : Fin n → ZMod p) i * x i) = 1 := by
            intro X
            simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, omegaP_zero,
              Complex.real_smul, mul_one, ← Complex.ofReal_sum, Cslib.Probability.PMF.sum_toReal,
              Complex.ofReal_one]
          rw [h1 D, h1 (uniformModP p n), sub_self, norm_zero]
          exact hδ0
        · have hu0 : ∑ u : Fin n → ZMod p, (uniformModP p n u).toReal •
              omegaP (∑ i : Fin n, a i * u i) = 0 := by
            simp only [uniformModP_eq_uniformOfFintype, PMF.uniformOfFintype_apply,
              Complex.real_smul, ← Finset.mul_sum]
            rw [sum_omegaP_dotProduct a]
            simp only [ha0, ↓reduceIte, mul_zero]
          rw [hu0, sub_zero]
          exact hD a ha0
      | succ d =>
        rcases Ds with _ | ⟨D, Ds'⟩
        · simp at hlen
        have hlen' : Ds'.length = d + 1 := by simpa using hlen
        have hD : IsSmallBiasModP δ D := hDs D List.mem_cons_self
        have hDs' : ∀ X ∈ Ds', IsSmallBiasModP δ X := fun X hX => hDs X (List.mem_cons_of_mem _ hX)
        let Sprev := pmfSumModPList Ds'
        let Scurr := pmfSumModPList (D :: Ds')
        let F : (Fin n → ZMod p) → ℂ := fun z => omegaP (MvPolynomial.eval z f)
        let α : ℂ := ∑ u : Fin n → ZMod p, (uniformModP p n u).toReal • F u
        let β : ℂ := ∑ z : Fin n → ZMod p, (Scurr z).toReal • F z
        have hF_norm : ∀ z, ‖F z‖ = 1 := fun z => norm_omegaP _
        have hexp_add : ∀ (X Y : PMF (Fin n → ZMod p)) (g : (Fin n → ZMod p) → ℂ),
            ∑ z : Fin n → ZMod p, (pmfAddModP X Y z).toReal • g z =
              ∑ x : Fin n → ZMod p, (X x).toReal •
                ∑ y : Fin n → ZMod p, (Y y).toReal • g (x + y) := by
          intro X Y g
          simp only [pmfAddModP_eq_bind, PMF.bind_apply, PMF.map_apply]
          have hpt : ∀ z : Fin n → ZMod p,
              (∑' x, X x * ∑' y,
                @ite ENNReal (z = x + y) (Classical.propDecidable _) (Y y) 0).toReal • g z =
              ∑ x, (X x).toReal • ∑ y, (Y y).toReal • (if z = x + y then g z else 0) := by
            intro z
            rw [tsum_fintype,
              ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top X x) (by
                rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun y _ => by
                  split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])),
              Finset.sum_smul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [ENNReal.toReal_mul, tsum_fintype, ENNReal.toReal_sum (fun y _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
              mul_smul, Finset.sum_smul]
            congr 1
            refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
          trans (∑ z : Fin n → ZMod p, ∑ x, (X x).toReal •
              ∑ y, (Y y).toReal • (if z = x + y then g z else 0))
          · refine Finset.sum_congr rfl fun z _ => ?_
            simpa using hpt z
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.smul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.smul_sum]
          congr 1
          rw [Finset.sum_eq_single (x + y)]
          · simp
          · intro z _ hz; simp [hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hβ_eq : β = ∑ y : Fin n → ZMod p, (Sprev y).toReal •
            ∑ x : Fin n → ZMod p, (D x).toReal • F (y + x) := hexp_add Sprev D F
        let G_y (y : Fin n → ZMod p) : ℂ := ∑ x : Fin n → ZMod p, (D x).toReal • F (y + x)
        have hjensen : ‖β - α‖ ^ 2 ≤ ∑ y : Fin n → ZMod p, (Sprev y).toReal * ‖G_y y - α‖ ^ 2 := by
          have hsub : β - α = ∑ y : Fin n → ZMod p, (Sprev y).toReal • (G_y y - α) := by
            rw [hβ_eq]
            simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
              Cslib.Probability.PMF.sum_toReal, one_smul]
            rfl
          rw [hsub]
          have htri : ‖∑ y : Fin n → ZMod p, (Sprev y).toReal • (G_y y - α)‖ ≤
              ∑ y : Fin n → ZMod p, (Sprev y).toReal * ‖G_y y - α‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
            rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → ZMod p))
            (fun y => Real.sqrt (Sprev y).toReal)
            (fun y => Real.sqrt (Sprev y).toReal * ‖G_y y - α‖)
          have h1 : ∑ y : Fin n → ZMod p, Real.sqrt (Sprev y).toReal *
              (Real.sqrt (Sprev y).toReal * ‖G_y y - α‖) =
              ∑ y : Fin n → ZMod p, (Sprev y).toReal * ‖G_y y - α‖ := by
            refine Finset.sum_congr rfl fun y _ => by
              rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
          have h2 : ∑ y : Fin n → ZMod p, (Real.sqrt (Sprev y).toReal) ^ 2 = 1 := by
            simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
            exact Cslib.Probability.PMF.sum_toReal Sprev
          have h3 : ∑ y : Fin n → ZMod p, (Real.sqrt (Sprev y).toReal * ‖G_y y - α‖) ^ 2 =
              ∑ y : Fin n → ZMod p, (Sprev y).toReal * ‖G_y y - α‖ ^ 2 := by
            refine Finset.sum_congr rfl fun y _ => by
              rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
          rw [h1, h2, h3, one_mul] at hcs
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
        let T1 : ℂ := ∑ x : Fin n → ZMod p, (D x).toReal •
          ∑ x' : Fin n → ZMod p, (D x').toReal •
            ∑ y : Fin n → ZMod p, (Sprev y).toReal • (F (y + x) * starRingEnd ℂ (F (y + x')))
        have hexp_jensen :
            ∑ y : Fin n → ZMod p, (Sprev y).toReal * ‖G_y y - α‖ ^ 2 =
              T1.re - 2 * (starRingEnd ℂ α * β).re + ‖α‖ ^ 2 := by
          have hpt : ∀ y : Fin n → ZMod p,
              ‖G_y y - α‖ ^ 2 = (G_y y * starRingEnd ℂ (G_y y)).re -
                2 * (starRingEnd ℂ α * G_y y).re + ‖α‖ ^ 2 := by
            intro y
            have h1 : (((‖G_y y - α‖ ^ 2 : ℝ) : ℂ)) = (G_y y - α) * starRingEnd ℂ (G_y y - α) := by
              rw [Complex.mul_conj', Complex.ofReal_pow]
            have hre := congrArg Complex.re h1
            simp only [Complex.ofReal_re, map_sub, mul_sub, sub_mul, Complex.sub_re] at hre
            have hc1 : (α * starRingEnd ℂ α).re = ‖α‖ ^ 2 := by
              rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
            have hc2 : (G_y y * starRingEnd ℂ α).re = (starRingEnd ℂ α * G_y y).re := by
              rw [mul_comm]
            have hc3 : (α * starRingEnd ℂ (G_y y)).re = (starRingEnd ℂ α * G_y y).re := by
              have := Complex.conj_re (starRingEnd ℂ α * G_y y)
              rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at this
              exact this
            linarith
          simp_rw [hpt, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          have hT1_re :
              ∑ y : Fin n → ZMod p, (Sprev y).toReal * (G_y y * starRingEnd ℂ (G_y y)).re =
                T1.re := by
            have hT1_eq : T1 = ∑ y : Fin n → ZMod p,
                (Sprev y).toReal • (G_y y * starRingEnd ℂ (G_y y)) := by
              calc T1
                  = ∑ x : Fin n → ZMod p, ∑ x' : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
                      (D x).toReal • (D x').toReal • (Sprev y).toReal •
                        (F (y + x) * starRingEnd ℂ (F (y + x'))) := by
                    simp only [T1, Finset.smul_sum]
                _ = ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p, ∑ x' : Fin n → ZMod p,
                      (D x).toReal • (D x').toReal • (Sprev y).toReal •
                        (F (y + x) * starRingEnd ℂ (F (y + x'))) :=
                    Finset.sum_congr rfl fun x _ => Finset.sum_comm
                _ = ∑ y : Fin n → ZMod p, ∑ x : Fin n → ZMod p, ∑ x' : Fin n → ZMod p,
                      (D x).toReal • (D x').toReal • (Sprev y).toReal •
                        (F (y + x) * starRingEnd ℂ (F (y + x'))) := Finset.sum_comm
                _ = ∑ y : Fin n → ZMod p, (Sprev y).toReal • (G_y y * starRingEnd ℂ (G_y y)) := by
                    refine Finset.sum_congr rfl fun y _ => ?_
                    simp only [G_y, map_sum, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
                    conv_rhs => rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
                    simp [Complex.real_smul]; ring
            rw [hT1_eq, Complex.re_sum]
            refine Finset.sum_congr rfl fun y _ => by simp [Complex.real_smul]
          have hcross_re :
              ∑ y : Fin n → ZMod p, (Sprev y).toReal * (2 * (starRingEnd ℂ α * G_y y).re) =
                2 * (starRingEnd ℂ α * β).re := by
            have hβ_G : β = ∑ y : Fin n → ZMod p, (Sprev y).toReal • G_y y := hβ_eq
            rw [hβ_G, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by
              simp [Complex.real_smul]; ring
          rw [hT1_re, hcross_re]
        have hcross_bound : ‖starRingEnd ℂ α * β - (‖α‖ ^ 2 : ℂ)‖ ≤ epsRec d := by
          have hαβ : starRingEnd ℂ α * β =
              ∑ v : Fin n → ZMod p, (uniformModP p n v).toReal •
                ∑ z : Fin n → ZMod p, (Scurr z).toReal • (F z * starRingEnd ℂ (F (z + v))) := by
            have hshift_u : ∀ z : Fin n → ZMod p,
                starRingEnd ℂ α = ∑ v : Fin n → ZMod p,
                  (uniformModP p n v).toReal • starRingEnd ℂ (F (z + v)) := by
              intro z
              simp only [α, map_sum, Complex.real_smul, map_mul, Complex.conj_ofReal]
              conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft z)]
              refine Finset.sum_congr rfl fun v _ => ?_
              simp [uniformModP_eq_uniformOfFintype]
            simp only [β, Finset.mul_sum]
            have hstep : ∀ z : Fin n → ZMod p,
                starRingEnd ℂ α * ((Scurr z).toReal • F z) =
                  ∑ v : Fin n → ZMod p, (uniformModP p n v).toReal •
                    ((Scurr z).toReal • (F z * starRingEnd ℂ (F (z + v)))) := by
              intro z
              rw [hshift_u z, Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => by simp [Complex.real_smul]; ring
            simp_rw [hstep]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => (Finset.smul_sum).symm
          have hα2 : (‖α‖ ^ 2 : ℂ) =
              ∑ v : Fin n → ZMod p, (uniformModP p n v).toReal •
                ∑ u : Fin n → ZMod p,
                  (uniformModP p n u).toReal • (F u * starRingEnd ℂ (F (u + v))) := by
            rw [← Complex.mul_conj', mul_comm]
            have hshift_u : ∀ u : Fin n → ZMod p,
                starRingEnd ℂ α = ∑ v : Fin n → ZMod p,
                  (uniformModP p n v).toReal • starRingEnd ℂ (F (u + v)) := by
              intro u
              simp only [α, map_sum, Complex.real_smul, map_mul, Complex.conj_ofReal]
              conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft u)]
              refine Finset.sum_congr rfl fun v _ => by simp [uniformModP_eq_uniformOfFintype]
            have hstep : ∀ u : Fin n → ZMod p,
                starRingEnd ℂ α * ((uniformModP p n u).toReal • F u) =
                  ∑ v : Fin n → ZMod p, (uniformModP p n v).toReal •
                    ((uniformModP p n u).toReal • (F u * starRingEnd ℂ (F (u + v)))) := by
              intro u
              rw [hshift_u u, Finset.sum_mul]
              refine Finset.sum_congr rfl fun v _ => by simp [Complex.real_smul]; ring
            calc starRingEnd ℂ α * α
                = ∑ u : Fin n → ZMod p, starRingEnd ℂ α * ((uniformModP p n u).toReal • F u) := by
                  simp only [α, Finset.mul_sum]
              _ = ∑ u : Fin n → ZMod p, ∑ v : Fin n → ZMod p, (uniformModP p n v).toReal •
                    ((uniformModP p n u).toReal • (F u * starRingEnd ℂ (F (u + v)))) :=
                  Finset.sum_congr rfl fun u _ => hstep u
              _ = ∑ v : Fin n → ZMod p, (uniformModP p n v).toReal •
                    ∑ u : Fin n → ZMod p,
                      (uniformModP p n u).toReal • (F u * starRingEnd ℂ (F (u + v))) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun v _ => (Finset.smul_sum).symm
          rw [hαβ, hα2, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          have hterm_v : ∀ v : Fin n → ZMod p,
              ‖(uniformModP p n v).toReal •
                  (∑ z : Fin n → ZMod p, (Scurr z).toReal • (F z * starRingEnd ℂ (F (z + v)))) -
                (uniformModP p n v).toReal •
                  (∑ u : Fin n → ZMod p,
                    (uniformModP p n u).toReal • (F u * starRingEnd ℂ (F (u + v))))‖ ≤
                (uniformModP p n v).toReal * epsRec d := by
            intro v
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hsplit_curr :
                (∑ z : Fin n → ZMod p, (Scurr z).toReal • (F z * starRingEnd ℂ (F (z + v)))) -
                (∑ u : Fin n → ZMod p,
                  (uniformModP p n u).toReal • (F u * starRingEnd ℂ (F (u + v)))) =
                ∑ x : Fin n → ZMod p, (D x).toReal •
                  ((∑ y : Fin n → ZMod p,
                      (Sprev y).toReal • (F (y + x) * starRingEnd ℂ (F (y + x + v)))) -
                   (∑ u : Fin n → ZMod p,
                      (uniformModP p n u).toReal •
                        (F (u + x) * starRingEnd ℂ (F (u + x + v))))) := by
              have hScurr : Scurr = pmfAddModP Sprev D := rfl
              rw [hScurr, hexp_add Sprev D (fun z => F z * starRingEnd ℂ (F (z + v)))]
              have hshift_x : ∀ x : Fin n → ZMod p,
                  ∑ u : Fin n → ZMod p,
                    (uniformModP p n u).toReal • (F (u + x) * starRingEnd ℂ (F (u + x + v))) =
                  ∑ u : Fin n → ZMod p,
                    (uniformModP p n u).toReal • (F u * starRingEnd ℂ (F (u + v))) := by
                intro x
                conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight x)]
                refine Finset.sum_congr rfl fun u _ => by simp [uniformModP_eq_uniformOfFintype]
              simp_rw [smul_sub, Finset.sum_sub_distrib, hshift_x, ← Finset.sum_smul,
                Cslib.Probability.PMF.sum_toReal, one_smul]
              congr 1
              calc ∑ y : Fin n → ZMod p, (Sprev y).toReal •
                      ∑ x : Fin n → ZMod p,
                        (D x).toReal • (F (y + x) * starRingEnd ℂ (F (y + x + v)))
                  = ∑ y : Fin n → ZMod p, ∑ x : Fin n → ZMod p,
                      (Sprev y).toReal • (D x).toReal •
                        (F (y + x) * starRingEnd ℂ (F (y + x + v))) := by
                    simp_rw [Finset.smul_sum]
                _ = ∑ x : Fin n → ZMod p, ∑ y : Fin n → ZMod p,
                      (D x).toReal • (Sprev y).toReal •
                        (F (y + x) * starRingEnd ℂ (F (y + x + v))) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                      smul_comm _ _ _
                _ = ∑ x : Fin n → ZMod p, (D x).toReal •
                      ∑ y : Fin n → ZMod p,
                        (Sprev y).toReal • (F (y + x) * starRingEnd ℂ (F (y + x + v))) := by
                    simp_rw [Finset.smul_sum]
            rw [hsplit_curr]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ x : Fin n → ZMod p,
                    ‖(D x).toReal •
                      ((∑ y : Fin n → ZMod p,
                          (Sprev y).toReal • (F (y + x) * starRingEnd ℂ (F (y + x + v)))) -
                       (∑ u : Fin n → ZMod p,
                          (uniformModP p n u).toReal •
                            (F (u + x) * starRingEnd ℂ (F (u + x + v)))))‖
                ≤ ∑ x : Fin n → ZMod p, (D x).toReal * epsRec d := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                  let fx : MvPolynomial (Fin n) (ZMod p) :=
                    MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (x i)) f
                  have hfx_deg : fx.totalDegree ≤ d + 2 := by
                    have hsub_deg : (fx - f).totalDegree ≤ d + 1 := totalDegree_shift_sub_le f hf x
                    have hadd : fx = (fx - f) + f := by ring
                    rw [hadd]
                    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) hf)
                  let gx : MvPolynomial (Fin n) (ZMod p) :=
                    -(MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) fx - fx)
                  have hgx_deg : gx.totalDegree ≤ d + 1 := by
                    rw [MvPolynomial.totalDegree_neg]
                    exact totalDegree_shift_sub_le fx hfx_deg v
                  have hgx_eval : ∀ y : Fin n → ZMod p,
                      omegaP (MvPolynomial.eval y gx) =
                        F (y + x) * starRingEnd ℂ (F (y + x + v)) := by
                    intro y
                    have he1 : MvPolynomial.eval y fx = MvPolynomial.eval (y + x) f :=
                      eval_aeval_shift f y x
                    have he2 : MvPolynomial.eval y
                        (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) fx) =
                        MvPolynomial.eval (y + x + v) f := by
                      rw [eval_aeval_shift fx y v, eval_aeval_shift f (y + v) x, add_right_comm]
                    have hval : MvPolynomial.eval y gx =
                        MvPolynomial.eval (y + x) f + (-MvPolynomial.eval (y + x + v) f) := by
                      simp only [gx, map_neg, map_sub, he1, he2]; ring
                    rw [hval, omegaP_add, ← conj_omegaP]
                  simp_rw [← hgx_eval]
                  exact ih (Nat.succ_pos d) Ds' hlen' hDs' gx hgx_deg
              _ = epsRec d := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
          calc ∑ v : Fin n → ZMod p, _ ≤
                ∑ v : Fin n → ZMod p, (uniformModP p n v).toReal * epsRec d :=
                Finset.sum_le_sum fun v _ => hterm_v v
            _ = epsRec d := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        let T1_unif : ℂ := ∑ x : Fin n → ZMod p, (D x).toReal •
          ∑ x' : Fin n → ZMod p, (D x').toReal •
            ∑ u : Fin n → ZMod p, (uniformModP p n u).toReal •
              (F (u + x) * starRingEnd ℂ (F (u + x')))
        have hT1_diff : ‖T1 - T1_unif‖ ≤ epsRec d := by
          simp only [T1, T1_unif, ← Finset.sum_sub_distrib, ← smul_sub]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ x : Fin n → ZMod p, ‖(D x).toReal • _‖
              ≤ ∑ x : Fin n → ZMod p, (D x).toReal * epsRec d := by
                refine Finset.sum_le_sum fun x _ => ?_
                rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                refine (norm_sum_le _ _).trans ?_
                calc ∑ x' : Fin n → ZMod p, ‖(D x').toReal • _‖
                    ≤ ∑ x' : Fin n → ZMod p, (D x').toReal * epsRec d := by
                      refine Finset.sum_le_sum fun x' _ => ?_
                      rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                      let fx : MvPolynomial (Fin n) (ZMod p) :=
                        MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (x i)) f
                      have hfx_deg : fx.totalDegree ≤ d + 2 := by
                        have hsub_deg : (fx - f).totalDegree ≤ d + 1 :=
                          totalDegree_shift_sub_le f hf x
                        have hadd : fx = (fx - f) + f := by ring
                        rw [hadd]
                        exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by omega) hf)
                      let gxx : MvPolynomial (Fin n) (ZMod p) :=
                        -(MvPolynomial.aeval
                          (fun i => MvPolynomial.X i + MvPolynomial.C ((x' - x) i)) fx - fx)
                      have hgxx_deg : gxx.totalDegree ≤ d + 1 := by
                        rw [MvPolynomial.totalDegree_neg]
                        exact totalDegree_shift_sub_le fx hfx_deg (x' - x)
                      have hgxx_eval : ∀ y : Fin n → ZMod p,
                          omegaP (MvPolynomial.eval y gxx) =
                            F (y + x) * starRingEnd ℂ (F (y + x')) := by
                        intro y
                        have he1 : MvPolynomial.eval y fx = MvPolynomial.eval (y + x) f :=
                          eval_aeval_shift f y x
                        have he2 : MvPolynomial.eval y
                            (MvPolynomial.aeval
                              (fun i => MvPolynomial.X i + MvPolynomial.C ((x' - x) i)) fx) =
                            MvPolynomial.eval (y + x') f := by
                          rw [eval_aeval_shift fx y (x' - x), eval_aeval_shift f (y + (x' - x)) x]
                          have hadd : (y + (x' - x)) + x = y + x' := by abel
                          rw [hadd]
                        have hval : MvPolynomial.eval y gxx =
                            MvPolynomial.eval (y + x) f + (-MvPolynomial.eval (y + x') f) := by
                          simp only [gxx, map_neg, map_sub, he1, he2]; ring
                        rw [hval, omegaP_add, ← conj_omegaP]
                      rw [Finset.sum_sub_distrib]
                      simp_rw [← hgxx_eval]
                      exact ih (Nat.succ_pos d) Ds' hlen' hDs' gxx hgxx_deg
                  _ = epsRec d := by
                    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
            _ = epsRec d := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
        have hT1_unif : T1_unif.re ≤ ‖α‖ ^ 2 + δ ^ 2 := by
          let F_hat (a : Fin n → ZMod p) : ℂ :=
            ∑ u : Fin n → ZMod p,
              (uniformModP p n u).toReal • (F u * starRingEnd ℂ (omegaP (∑ i, a i * u i)))
          have hunif_val : ∀ u : Fin n → ZMod p,
              ((uniformModP p n u).toReal : ℂ) = ((p : ℂ) ^ n)⁻¹ := by
            intro u
            simp only [uniformModP_eq_uniformOfFintype, PMF.uniformOfFintype_apply,
              Fintype.card_fun, ZMod.card,
              Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
            push_cast; rfl
          have hF_inv : ∀ y : Fin n → ZMod p,
              F y = ∑ a : Fin n → ZMod p, F_hat a * omegaP (∑ i, a i * y i) := by
            intro y
            have hrhs_eq :
                ∑ a : Fin n → ZMod p, F_hat a * omegaP (∑ i, a i * y i) =
                ((p : ℂ) ^ n)⁻¹ * ∑ u : Fin n → ZMod p, ∑ a : Fin n → ZMod p,
                  F u * starRingEnd ℂ (omegaP (∑ i, a i * u i)) * omegaP (∑ i, a i * y i) := by
              calc ∑ a : Fin n → ZMod p, F_hat a * omegaP (∑ i, a i * y i)
                  = ∑ a : Fin n → ZMod p, ∑ u : Fin n → ZMod p,
                      ((p : ℂ) ^ n)⁻¹ * (F u * starRingEnd ℂ (omegaP (∑ i, a i * u i)) *
                        omegaP (∑ i, a i * y i)) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    simp only [F_hat, Complex.real_smul, hunif_val, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun u _ => by ring
                _ = ∑ u : Fin n → ZMod p, ∑ a : Fin n → ZMod p,
                      ((p : ℂ) ^ n)⁻¹ * (F u * starRingEnd ℂ (omegaP (∑ i, a i * u i)) *
                        omegaP (∑ i, a i * y i)) := Finset.sum_comm
                _ = _ := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
            rw [hrhs_eq]
            have hinner : ∀ u : Fin n → ZMod p,
                ∑ a : Fin n → ZMod p,
                    F u * starRingEnd ℂ (omegaP (∑ i, a i * u i)) * omegaP (∑ i, a i * y i) =
                  F u * if y - u = 0 then ((p : ℂ) ^ n) else 0 := by
              intro u
              rw [← sum_omegaP_dotProduct (y - u), Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [mul_assoc, conj_omegaP, ← omegaP_add]
              congr 2
              rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
            simp_rw [hinner]
            rw [Finset.sum_eq_single y]
            · simp only [sub_self, ↓reduceIte]
              have hp_ne : ((p : ℂ) ^ n) ≠ 0 :=
                pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
              field_simp [hp_ne]
            · intro u _ huy
              have hne : y - u ≠ 0 := sub_ne_zero.mpr huy.symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ y) h
          have hT1_fourier : T1_unif =
              ∑ a : Fin n → ZMod p, ((‖F_hat a‖ ^ 2 * ‖biasModP D a‖ ^ 2 : ℝ) : ℂ) := by
            have hconv : ∀ x x' : Fin n → ZMod p,
                ∑ u : Fin n → ZMod p,
                    (uniformModP p n u).toReal • (F (u + x) * starRingEnd ℂ (F (u + x'))) =
                ∑ a : Fin n → ZMod p, (‖F_hat a‖ ^ 2 : ℂ) *
                  (omegaP (∑ i, a i * x i) * starRingEnd ℂ (omegaP (∑ i, a i * x' i))) := by
              intro x x'
              have hexp_u : ∀ u : Fin n → ZMod p,
                  F (u + x) * starRingEnd ℂ (F (u + x')) =
                  ∑ a : Fin n → ZMod p, ∑ b : Fin n → ZMod p,
                    F_hat a * starRingEnd ℂ (F_hat b) *
                    omegaP (∑ i, (a - b) i * u i) *
                    (omegaP (∑ i, a i * x i) * starRingEnd ℂ (omegaP (∑ i, b i * x' i))) := by
                intro u
                rw [hF_inv (u + x), hF_inv (u + x'), map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                have ha_add : omegaP (∑ i, a i * (u + x) i) =
                    omegaP (∑ i, a i * u i) * omegaP (∑ i, a i * x i) := by
                  rw [← omegaP_add]; congr 1
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => by simp [mul_add]
                have hb_add : omegaP (∑ i, b i * (u + x') i) =
                    omegaP (∑ i, b i * u i) * omegaP (∑ i, b i * x' i) := by
                  rw [← omegaP_add]; congr 1
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => by simp [mul_add]
                have hab_u : omegaP (∑ i, a i * u i) * starRingEnd ℂ (omegaP (∑ i, b i * u i)) =
                    omegaP (∑ i, (a - b) i * u i) := by
                  rw [conj_omegaP, ← omegaP_add]
                  congr 1
                  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ => by simp [sub_mul]
                rw [ha_add, hb_add, map_mul, map_mul, ← hab_u]
                ring
              simp_rw [hexp_u, Finset.smul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              have hinner_b : ∀ b : Fin n → ZMod p,
                  ∑ u : Fin n → ZMod p, (uniformModP p n u).toReal •
                    (F_hat a * starRingEnd ℂ (F_hat b) * omegaP (∑ i, (a - b) i * u i) *
                      (omegaP (∑ i, a i * x i) * starRingEnd ℂ (omegaP (∑ i, b i * x' i)))) =
                  if a = b then (‖F_hat a‖ ^ 2 : ℂ) *
                    (omegaP (∑ i, a i * x i) * starRingEnd ℂ (omegaP (∑ i, a i * x' i)))
                  else 0 := by
                intro b
                simp only [Complex.real_smul, hunif_val]
                have hpull :
                    ∑ u : Fin n → ZMod p,
                      ((p : ℂ) ^ n)⁻¹ *
                        (F_hat a * starRingEnd ℂ (F_hat b) * omegaP (∑ i, (a - b) i * u i) *
                          (omegaP (∑ i, a i * x i) * starRingEnd ℂ (omegaP (∑ i, b i * x' i)))) =
                    ((p : ℂ) ^ n)⁻¹ * F_hat a * starRingEnd ℂ (F_hat b) *
                      (omegaP (∑ i, a i * x i) * starRingEnd ℂ (omegaP (∑ i, b i * x' i))) *
                      ∑ u : Fin n → ZMod p, omegaP (∑ i, (a - b) i * u i) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
                rw [hpull, sum_omegaP_dotProduct (a - b)]
                by_cases hab : a = b
                · subst hab
                  simp only [sub_self, ↓reduceIte]
                  have hp_ne : ((p : ℂ) ^ n) ≠ 0 :=
                    pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
                  rw [← Complex.mul_conj']
                  field_simp [hp_ne]
                · simp only [sub_ne_zero.mpr hab, hab, ↓reduceIte, mul_zero]
              simp_rw [hinner_b]
              rw [Finset.sum_eq_single a]
              · simp
              · intro b _ hb; simp [hb.symm]
              · intro h; exact absurd (Finset.mem_univ a) h
            simp only [T1_unif]
            simp_rw [hconv, Finset.smul_sum]
            conv_lhs =>
              arg 2; ext x; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hbias_sq :
                ∑ x : Fin n → ZMod p, ∑ x' : Fin n → ZMod p,
                  (D x).toReal • (D x').toReal •
                    ((‖F_hat a‖ ^ 2 : ℂ) *
                      (omegaP (∑ i, a i * x i) * starRingEnd ℂ (omegaP (∑ i, a i * x' i)))) =
                (‖F_hat a‖ ^ 2 : ℂ) * (biasModP D a * starRingEnd ℂ (biasModP D a)) := by
              simp only [biasModP_eq_sum, Complex.real_smul, map_sum, map_mul, Complex.conj_ofReal,
                Finset.sum_mul, Finset.mul_sum]
              conv_rhs => rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
            rw [hbias_sq, Complex.mul_conj']
            push_cast; rfl
          have hT1_re : T1_unif.re =
              ∑ a : Fin n → ZMod p, ‖F_hat a‖ ^ 2 * ‖biasModP D a‖ ^ 2 := by
            rw [hT1_fourier, Complex.re_sum]
            refine Finset.sum_congr rfl fun a _ => Complex.ofReal_re _
          have hpar_F : ∑ a : Fin n → ZMod p, ‖F_hat a‖ ^ 2 = 1 := by
            have h := congrArg Complex.re
              (show ∑ u : Fin n → ZMod p, (uniformModP p n u).toReal •
                (F u * starRingEnd ℂ (F u)) = ∑ a : Fin n → ZMod p, (‖F_hat a‖ ^ 2 : ℂ) from by
              have h0 : ∑ u : Fin n → ZMod p, (uniformModP p n u).toReal •
                  (F u * starRingEnd ℂ (F u)) =
                  ∑ a : Fin n → ZMod p, (‖F_hat a‖ ^ 2 : ℂ) := by
                have hpt_u : ∀ u : Fin n → ZMod p,
                    F u * starRingEnd ℂ (F u) =
                    ∑ a : Fin n → ZMod p, ∑ b : Fin n → ZMod p,
                      F_hat a * starRingEnd ℂ (F_hat b) * omegaP (∑ i, (a - b) i * u i) := by
                  intro u
                  rw [hF_inv u, map_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  have hab : omegaP (∑ i, a i * u i) * starRingEnd ℂ (omegaP (∑ i, b i * u i)) =
                      omegaP (∑ i, (a - b) i * u i) := by
                    rw [conj_omegaP, ← omegaP_add]
                    congr 1
                    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun i _ => by simp [sub_mul]
                  rw [map_mul, ← hab]; ring
                simp_rw [hpt_u, Finset.smul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                have hinner_b : ∀ b : Fin n → ZMod p,
                    ∑ u : Fin n → ZMod p, (uniformModP p n u).toReal •
                      (F_hat a * starRingEnd ℂ (F_hat b) * omegaP (∑ i, (a - b) i * u i)) =
                    if a = b then (‖F_hat a‖ ^ 2 : ℂ) else 0 := by
                  intro b
                  simp only [Complex.real_smul, hunif_val]
                  have hpull :
                      ∑ u : Fin n → ZMod p, ((p : ℂ) ^ n)⁻¹ *
                        (F_hat a * starRingEnd ℂ (F_hat b) * omegaP (∑ i, (a - b) i * u i)) =
                      ((p : ℂ) ^ n)⁻¹ * F_hat a * starRingEnd ℂ (F_hat b) *
                        ∑ u : Fin n → ZMod p, omegaP (∑ i, (a - b) i * u i) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
                  rw [hpull, sum_omegaP_dotProduct (a - b)]
                  by_cases hab : a = b
                  · subst hab; simp only [sub_self, ↓reduceIte]
                    have hp_ne : ((p : ℂ) ^ n) ≠ 0 :=
                      pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
                    rw [← Complex.mul_conj']; field_simp [hp_ne]
                  · simp only [sub_ne_zero.mpr hab, hab, ↓reduceIte, mul_zero]
                simp_rw [hinner_b]
                rw [Finset.sum_eq_single a]
                · simp
                · intro b _ hb; simp [hb.symm]
                · intro h; exact absurd (Finset.mem_univ a) h
              exact h0)
            have hlhs : (∑ u : Fin n → ZMod p,
                (uniformModP p n u).toReal • (F u * starRingEnd ℂ (F u))).re = 1 := by
              have h1 : ∀ u, F u * starRingEnd ℂ (F u) = 1 := fun u => by
                rw [Complex.mul_conj', hF_norm u]; simp
              simp_rw [h1, Complex.real_smul, mul_one, ← Complex.ofReal_sum,
                Cslib.Probability.PMF.sum_toReal, Complex.ofReal_one, Complex.one_re]
            have hrhs : (∑ a : Fin n → ZMod p, (‖F_hat a‖ ^ 2 : ℂ)).re =
                ∑ a : Fin n → ZMod p, ‖F_hat a‖ ^ 2 := by
              rw [Complex.re_sum]
              refine Finset.sum_congr rfl fun a _ => by
                rw [← Complex.ofReal_pow, Complex.ofReal_re]
            linarith
          rw [hT1_re, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → ZMod p))]
          have h0_F : F_hat 0 = α := by
            simp [F_hat, α, omegaP_zero]
          have h0_D : biasModP D 0 = 1 := by
            simp only [biasModP_eq_sum, Pi.zero_apply, zero_mul, Finset.sum_const_zero, omegaP_zero,
              Complex.real_smul, mul_one, ← Complex.ofReal_sum, Cslib.Probability.PMF.sum_toReal,
              Complex.ofReal_one]
          rw [h0_F, h0_D, norm_one, one_pow, mul_one]
          have hrest : ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod p),
              ‖F_hat a‖ ^ 2 * ‖biasModP D a‖ ^ 2 ≤ δ ^ 2 := by
            calc _ ≤ ∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod p), ‖F_hat a‖ ^ 2 * δ ^ 2 :=
                  Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) (hD a (Finset.mem_erase.mp ha).1) 2)
                    (sq_nonneg _)
              _ = (∑ a ∈ Finset.univ.erase (0 : Fin n → ZMod p), ‖F_hat a‖ ^ 2) * δ ^ 2 :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ 1 * δ ^ 2 := by
                  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
                  rw [← hpar_F]
                  exact Finset.sum_le_univ_sum_of_nonneg fun a => sq_nonneg _
              _ = δ ^ 2 := one_mul _
          linarith
        have hT1_re_le : T1.re ≤ ‖α‖ ^ 2 + epsRec d + δ ^ 2 := by
          have hre_diff : T1.re - T1_unif.re ≤ epsRec d := by
            have h1 := Complex.re_le_norm (T1 - T1_unif)
            simp only [Complex.sub_re] at h1
            linarith
          linarith
        have hcross_re_ge : ‖α‖ ^ 2 - epsRec d ≤ (starRingEnd ℂ α * β).re := by
          have h1 := Complex.re_le_norm ((‖α‖ ^ 2 : ℂ) - starRingEnd ℂ α * β)
          rw [norm_sub_rev] at h1
          simp only [Complex.sub_re] at h1
          have hre_norm : ((‖α‖ ^ 2 : ℂ)).re = ‖α‖ ^ 2 := by
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          rw [hre_norm] at h1
          linarith
        have hsq : ‖β - α‖ ^ 2 ≤ 4 * epsRec d := by
          have hδ2 : δ ^ 2 ≤ epsRec d := by
            have : δ ^ 2 ≤ δ := by nlinarith
            exact this.trans (heps_ge_δ d)
          linarith [hjensen, hexp_jensen, hT1_re_le, hcross_re_ge, hδ2]
        have hsqrt : ‖β - α‖ ≤ 2 * Real.sqrt (epsRec d) := by
          have h1 : ‖β - α‖ ≤ Real.sqrt (4 * epsRec d) := Real.le_sqrt_of_sq_le hsq
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4] at h1
          exact h1
        exact hsqrt
  have heps_closed : ∀ k : ℕ, epsRec k ≤ 4 * δ ^ ((2 : ℝ) ^ (-(k : ℤ))) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zpow_zero, Real.rpow_one]
      change δ ≤ 4 * δ
      linarith
    | succ k ih =>
      change 2 * Real.sqrt (epsRec k) ≤ 4 * δ ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
      have h1 : 2 * Real.sqrt (epsRec k) ≤ 2 * Real.sqrt (4 * δ ^ ((2 : ℝ) ^ (-(k : ℤ)))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ih) (by norm_num)
      refine h1.trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hδ0]
      have hexp : (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2) = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      rw [hexp, ← mul_assoc]; norm_num
  intro d hd Ds hlen hDs f hf
  have hsub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Int.ofNat_sub hd
  rw [← hsub]
  exact (heps_main d hd Ds hlen hDs f hf).trans (heps_closed (d - 1))

/-- **Viola (2009) Theorem 1 (Character-bias induction)** over any prime field `ZMod p`:
let `D : PMF (Fin n → ZMod p)` be `δ`-biased (`0 ≤ δ ≤ 1`), and let `S_d` be the sum of `d`
independent copies of `D`. For any `f : MvPolynomial (Fin n) (ZMod p)` of total degree `≤ d`
(`d ≥ 1`),
`‖𝔼_{x ~ S_d}[ω_p(f(x))] - 𝔼_{u ~ U}[ω_p(f(u))]‖ ≤ 4 * δ ^ (1 / 2 ^ (d - 1))`. -/
theorem viola_sum_char_bias {p n : ℕ} [Fact p.Prime] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {D : PMF (Fin n → ZMod p)} (hD : IsSmallBiasModP δ D) :
    ∀ d : ℕ, 1 ≤ d → ∀ f : MvPolynomial (Fin n) (ZMod p), f.totalDegree ≤ d →
      ‖(∑ x : Fin n → ZMod p, (pmfSumModP d D x).toReal • omegaP (MvPolynomial.eval x f)) -
        (∑ u : Fin n → ZMod p, (uniformModP p n u).toReal • omegaP (MvPolynomial.eval u f))‖ ≤
        4 * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ))) := by
  intro d hd f hf
  rw [pmfSumModP_eq_pmfSumModPList]
  exact viola_sum_char_bias_list hδ0 hδ1 d hd (List.replicate d D) (List.length_replicate)
    (fun X hX => by rw [List.mem_replicate.mp hX |>.2]; exact hD) f hf

/-- **Lemma `lem:viola-d`** (heterogeneous list form, vector-valued statistical distance):
if `Ds` is a list of `d ≥ 1` distributions on `Fin n → ZMod p`, each `δ`-biased (`0 ≤ δ ≤ 1`),
then `pmfSumModPList Ds` fools any `k`-tuple of degree-`≤ d` polynomials
`f : Fin k → MvPolynomial (Fin n) (ZMod p)` in total variation distance with error
`≤ 2 * (p : ℝ) ^ (k / 2) * δ ^ (1 / 2 ^ (d - 1))`. -/
theorem lem_viola_d_list {p n k d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) {Ds : List (PMF (Fin n → ZMod p))} (hlen : Ds.length = d)
    (hDs : ∀ D ∈ Ds, IsSmallBiasModP δ D)
    (f : Fin k → MvPolynomial (Fin n) (ZMod p)) (hf : ∀ r : Fin k, (f r).totalDegree ≤ d) :
    let evalF : (Fin n → ZMod p) → (Fin k → ZMod p) := fun x r => MvPolynomial.eval x (f r)
    dist ((pmfSumModPList Ds).map evalF) ((uniformModP p n).map evalF) ≤
      2 * Real.sqrt ((p : ℝ) ^ k) * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ))) := by
  classical
  intro evalF
  let X := (pmfSumModPList Ds).map evalF
  let Y := (uniformModP p n).map evalF
  have hchar : ∀ a : Fin k → ZMod p,
      ‖biasModP X a - biasModP Y a‖ ≤ if a = 0 then 0 else 4 * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ))) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have h1 : ∀ Z : PMF (Fin k → ZMod p), biasModP Z 0 = 1 := fun Z => by
        simp only [biasModP_eq_sum, Pi.zero_apply, zero_mul, Finset.sum_const_zero, omegaP_zero,
          Complex.real_smul, mul_one, ← Complex.ofReal_sum, Cslib.Probability.PMF.sum_toReal,
          Complex.ofReal_one]
      simp only [↓reduceIte, h1 X, h1 Y, sub_self, norm_zero, le_refl]
    · simp only [ha, ↓reduceIte]
      let g : MvPolynomial (Fin n) (ZMod p) := ∑ r : Fin k, MvPolynomial.C (a r) * f r
      have hg_deg : g.totalDegree ≤ d :=
        totalDegree_finset_sum_le _ _ d fun r _ =>
          (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, hf r])
      have hmap_bias : ∀ Z : PMF (Fin n → ZMod p),
          biasModP (Z.map evalF) a =
            ∑ x : Fin n → ZMod p, (Z x).toReal • omegaP (MvPolynomial.eval x g) := by
        intro Z
        simp only [biasModP_eq_sum]
        have hterm : ∀ z : Fin k → ZMod p,
            ((Z.map evalF) z).toReal • omegaP (∑ r, a r * z r) =
            ∑ x : Fin n → ZMod p,
              (if z = evalF x then (Z x).toReal else 0) • omegaP (∑ r, a r * z r) := by
          intro z
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun x _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
            Finset.sum_smul]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (evalF x)]
        · simp [g, evalF]
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmap_bias (pmfSumModPList Ds), hmap_bias (uniformModP p n)]
      exact viola_sum_char_bias_list hδ0 hδ1 d hd Ds hlen hDs g hg_deg
  have hL2 :
      ∑ z : Fin k → ZMod p, ((X z).toReal - (Y z).toReal) ^ 2 =
        ((p : ℝ) ^ k)⁻¹ * ∑ a : Fin k → ZMod p, ‖biasModP X a - biasModP Y a‖ ^ 2 := by
    have hce :
        ((∑ z : Fin k → ZMod p, ((X z).toReal - (Y z).toReal) ^ 2 : ℝ) : ℂ) =
        ((((p : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * ∑ a : Fin k → ZMod p,
          (biasModP X a - biasModP Y a) * starRingEnd ℂ (biasModP X a - biasModP Y a) := by
      have hdiff : ∀ a : Fin k → ZMod p,
          biasModP X a - biasModP Y a =
            ∑ z : Fin k → ZMod p,
              (((X z).toReal - (Y z).toReal : ℝ) : ℂ) * omegaP (∑ r, a r * z r) := by
        intro a
        simp only [biasModP_eq_sum, ← Finset.sum_sub_distrib, Complex.real_smul]
        refine Finset.sum_congr rfl fun z _ => by push_cast; ring
      simp_rw [hdiff, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs =>
        arg 2; ext z; rw [Finset.sum_comm]
      have hinner : ∀ z₁ z₂ : Fin k → ZMod p,
          ∑ a : Fin k → ZMod p,
            ((((p : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
              ((((X z₁).toReal - (Y z₁).toReal : ℝ) : ℂ) * omegaP (∑ r, a r * z₁ r) *
              ((((X z₂).toReal - (Y z₂).toReal : ℝ) : ℂ) *
                starRingEnd ℂ (omegaP (∑ r, a r * z₂ r)))) =
          ((((p : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
            ((((X z₁).toReal - (Y z₁).toReal : ℝ) : ℂ) *
              (((X z₂).toReal - (Y z₂).toReal : ℝ) : ℂ) *
              if z₁ - z₂ = 0 then ((p : ℂ) ^ k) else 0) := by
        intro z₁ z₂
        rw [← sum_omegaP_dotProduct (z₁ - z₂), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : omegaP (∑ r, a r * z₁ r) * starRingEnd ℂ (omegaP (∑ r, a r * z₂ r)) =
            omegaP (∑ r, (z₁ - z₂) r * a r) := by
          rw [conj_omegaP, ← omegaP_add]
          congr 1
          rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by simp only [Pi.sub_apply]; ring
        rw [← h1]; ring
      simp_rw [hinner]
      have hdiag : ∀ z₁ : Fin k → ZMod p,
          ∑ z₂ : Fin k → ZMod p,
            ((((p : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
              ((((X z₁).toReal - (Y z₁).toReal : ℝ) : ℂ) *
                (((X z₂).toReal - (Y z₂).toReal : ℝ) : ℂ) *
                (if z₁ - z₂ = 0 then ((p : ℂ) ^ k) else 0)) =
          ((((X z₁).toReal - (Y z₁).toReal) ^ 2 : ℝ) : ℂ) := by
        intro z₁
        rw [Finset.sum_eq_single z₁]
        · simp only [sub_self, ↓reduceIte]
          have hp_ne : ((p : ℂ) ^ k) ≠ 0 :=
            pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
          push_cast; field_simp [hp_ne]
        · intro z₂ _ hne; simp [sub_ne_zero.mpr hne.symm]
        · intro h; exact absurd (Finset.mem_univ z₁) h
      simp_rw [hdiag, Complex.ofReal_sum]
    have hre := congrArg Complex.re hce
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hrhs_re : (∑ a : Fin k → ZMod p,
        (biasModP X a - biasModP Y a) * starRingEnd ℂ (biasModP X a - biasModP Y a)).re =
        ∑ a : Fin k → ZMod p, ‖biasModP X a - biasModP Y a‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hrhs_re] at hre
    exact hre
  have hL2_le : ∑ z : Fin k → ZMod p, ((X z).toReal - (Y z).toReal) ^ 2 ≤
      (4 * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ)))) ^ 2 := by
    rw [hL2]
    have hsum_le : ∑ a : Fin k → ZMod p, ‖biasModP X a - biasModP Y a‖ ^ 2 ≤
        ((p : ℝ) ^ k) * (4 * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ)))) ^ 2 := by
      calc _ ≤ ∑ _a : Fin k → ZMod p, (4 * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ)))) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            have ha := hchar a
            by_cases h0 : a = 0
            · subst h0
              simp only [↓reduceIte] at ha
              have h0' : ‖biasModP X 0 - biasModP Y 0‖ = 0 := le_antisymm ha (norm_nonneg _)
              rw [h0', zero_pow (by norm_num)]; positivity
            · simp only [h0, ↓reduceIte] at ha
              exact pow_le_pow_left₀ (norm_nonneg _) ha 2
        _ = (p : ℝ) ^ k * (4 * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ)))) ^ 2 := by
            simp [ZMod.card]
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ k :=
      pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) k
    calc ((p : ℝ) ^ k)⁻¹ * ∑ a : Fin k → ZMod p, ‖biasModP X a - biasModP Y a‖ ^ 2
        ≤ ((p : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ k * (4 * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ)))) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hp_pos.le)
      _ = (4 * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ)))) ^ 2 := by field_simp [hp_pos.ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → ZMod p))
    (fun _ => (1 : ℝ)) (fun z => |(X z).toReal - (Y z).toReal|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs, Nat.cast_pow] at hcs
  set L : ℝ := ∑ z : Fin k → ZMod p, |(X z).toReal - (Y z).toReal|
  set R : ℝ := 4 * Real.sqrt ((p : ℝ) ^ k) * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ)))
  have hsum_sq : L ^ 2 ≤ R ^ 2 := by
    have hrhs : R ^ 2 = (p : ℝ) ^ k * (4 * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ)))) ^ 2 := by
      dsimp [R]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hrhs]
    exact hcs.trans (mul_le_mul_of_nonneg_left hL2_le (by positivity))
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun z _ => abs_nonneg _
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hδ0 _)
  have hsum_abs : L ≤ R := by nlinarith
  rw [Cslib.Probability.PMF.dist_eq]
  change L / 2 ≤ 2 * Real.sqrt ((p : ℝ) ^ k) * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ)))
  have hR_half : R / 2 = 2 * Real.sqrt ((p : ℝ) ^ k) * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ))) := by
    dsimp [R]; ring
  linarith

/-- **Lemma `lem:viola-d`** (vector-valued statistical distance form):
if `D : PMF (Fin n → ZMod p)` is `δ`-biased (`0 ≤ δ ≤ 1`), then the sum `S_d = pmfSumModP d D`
of `d` independent copies (`d ≥ 1`) fools any `k`-tuple of degree-`≤ d` polynomials
`f : Fin k → MvPolynomial (Fin n) (ZMod p)` in total variation distance with error
`≤ 2 * (p : ℝ) ^ (k / 2) * δ ^ (1 / 2 ^ (d - 1))`. -/
theorem lem_viola_d {p n k d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {D : PMF (Fin n → ZMod p)} (hD : IsSmallBiasModP δ D)
    (f : Fin k → MvPolynomial (Fin n) (ZMod p)) (hf : ∀ r : Fin k, (f r).totalDegree ≤ d) :
    let evalF : (Fin n → ZMod p) → (Fin k → ZMod p) := fun x r => MvPolynomial.eval x (f r)
    dist ((pmfSumModP d D).map evalF) ((uniformModP p n).map evalF) ≤
      2 * Real.sqrt ((p : ℝ) ^ k) * δ ^ ((2 : ℝ) ^ (-(d - 1 : ℤ))) := by
  intro evalF
  rw [pmfSumModP_eq_pmfSumModPList]
  exact lem_viola_d_list hd hδ0 hδ1 (Ds := List.replicate d D) List.length_replicate
    (fun X hX => by rw [List.mem_replicate.mp hX |>.2]; exact hD) f hf

/-! ### Corollary `cor:N_p-fool-polynomial` and `ZMod p` small-bias conditioning -/

/-- Projection from `Fin n → ZMod p` to `BitString n`: bit `i` is `true` iff `x i = 1`.
Under `uniformModP p n`, this has the exact distribution `biasedNoise n p` (`N_p`). -/
@[expose] def projModPToBits {p n : ℕ} (x : Fin n → ZMod p) : BitString n :=
  fun i => decide (x i = 1)

/-- Coordinate evaluation of `projModPToBits`. -/
theorem projModPToBits_apply {p n : ℕ} (x : Fin n → ZMod p) (i : Fin n) :
    projModPToBits x i = decide (x i = 1) := rfl

/-- `projModPToBits` maps `uniformModP p n` to `biasedNoise n p` (`N_p`). -/
theorem map_projModPToBits_uniformModP {p n : ℕ} [Fact p.Prime] :
    (uniformModP p n).map (projModPToBits (p := p)) = biasedNoise n p := by
  classical
  ext b
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniformModP_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
    ZMod.card, Fintype.card_fin,
    eq_comm (a := b)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : Fin n → ZMod p => projModPToBits x = b).card =
      ∏ i : Fin n, if b i then 1 else p - 1 := by
    let S (i : Fin n) : Finset (ZMod p) :=
      Finset.univ.filter fun y : ZMod p => decide (y = 1) = b i
    have hpi : (Finset.univ.filter fun x : Fin n → ZMod p => projModPToBits x = b) =
        Fintype.piFinset S := by
      ext x; simp [Fintype.mem_piFinset, S, projModPToBits, funext_iff]
    rw [hpi, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hb : b i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcomp : (S i).card + (Finset.univ.filter fun y : ZMod p => y = 1).card = p := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (ZMod p))) (p := fun y => y = 1)
        have h1 : (Finset.univ.filter fun y : ZMod p => ¬ y = 1) = S i := by
          ext y; simp [S, hb]
        rw [h1, add_comm] at h
        simpa [ZMod.card] using h
      have hone : (Finset.univ.filter fun y : ZMod p => y = 1).card = 1 := by
        rw [Finset.card_eq_one]; exact ⟨1, by ext y; simp⟩
      omega
    · simp only [↓reduceIte]
      rw [Finset.card_eq_one]; exact ⟨1, by ext y; simp [S, hb]⟩
  rw [hcard]
  have hp_ne : (p : NNReal) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hbn : biasedNoise n p b =
      ∏ i : Fin n, if b i then ((p : NNReal)⁻¹ : ENNReal) else (1 - (p : NNReal)⁻¹ : NNReal) := by
    rw [biasedNoise_eq_bernoulliBits, bernoulliBits_apply n (p : ℝ)⁻¹ b]
    have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p))
    have hq : (⟨min 1 (max 0 (p : ℝ)⁻¹), le_min zero_le_one (le_max_left 0 _)⟩ : NNReal) =
        (p : NNReal)⁻¹ := by
      ext; simp [min_eq_right hp1]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases b i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun q : NNReal => ((1 - q : NNReal) : ENNReal)) hq
    · simp only [↓reduceIte]
      exact (congrArg (fun q : NNReal => (q : ENNReal)) hq).trans (ENNReal.coe_inv hp_ne)
  rw [hbn]
  have hcast : ((p ^ n : ℕ) : ENNReal) = ∏ _i : Fin n, (p : ENNReal) := by
    simp [Nat.cast_pow]
  rw [hcast, ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (ENNReal.natCast_ne_top p)),
    Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases b i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnn : (1 - (p : NNReal)⁻¹ : NNReal) = ((p - 1 : ℕ) : NNReal) * (p : NNReal)⁻¹ := by
      apply mul_right_cancel₀ hp_ne
      rw [tsub_mul, one_mul, inv_mul_cancel₀ hp_ne, mul_assoc, inv_mul_cancel₀ hp_ne, mul_one]
      ext
      simp only [NNReal.coe_sub (by exact_mod_cast (by omega : 1 ≤ p) : (1 : NNReal) ≤ p),
        NNReal.coe_natCast, NNReal.coe_one, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hnn, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv hp_ne, ENNReal.coe_natCast]
  · simp only [↓reduceIte, Nat.cast_one, one_mul]
    rw [← ENNReal.coe_natCast p]

private theorem eval_aeval_comp {p n : ℕ} (h : Fin n → MvPolynomial (Fin n) (ZMod p))
    (f : MvPolynomial (Fin n) (ZMod p)) (x : Fin n → ZMod p) :
    MvPolynomial.eval x (MvPolynomial.aeval h f) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hf]

private theorem totalDegree_finset_prod_le {R : Type*} [CommSemiring R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- **Corollary `cor:N_p-fool-polynomial`** (heterogeneous list form): if `Ds` is a list of
`(p - 1) * d` distributions on `Fin n → ZMod p`, each `δ`-biased (`0 ≤ δ ≤ 1`), then
`projModPToBits (pmfSumModPList Ds)` fools every `k`-tuple of degree-`≤ d` polynomials
`f : Fin k → MvPolynomial (Fin n) (ZMod p)` on `biasedNoise n p` (`N_p`) with statistical distance
at most `2 * √(p ^ k) * δ ^ (1 / 2 ^ ((p - 1) * d - 1))`. -/
theorem cor_Np_fool_polynomial_list {p n k d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {Ds : List (PMF (Fin n → ZMod p))} (hlen : Ds.length = (p - 1) * d)
    (hDs : ∀ D ∈ Ds, IsSmallBiasModP δ D)
    (f : Fin k → MvPolynomial (Fin n) (ZMod p)) (hf : ∀ r : Fin k, (f r).totalDegree ≤ d) :
    let evalBool : BitString n → (Fin k → ZMod p) :=
      fun b r => MvPolynomial.eval (fun i => if b i then (1 : ZMod p) else 0) (f r)
    let Ddeg := (p - 1) * d
    dist (((pmfSumModPList Ds).map projModPToBits).map evalBool)
        ((biasedNoise n p).map evalBool) ≤
      2 * Real.sqrt ((p : ℝ) ^ k) * δ ^ ((2 : ℝ) ^ (-(Ddeg - 1 : ℤ))) := by
  classical
  intro evalBool Ddeg
  let indPoly (i : Fin n) : MvPolynomial (Fin n) (ZMod p) :=
    1 - (MvPolynomial.X i - 1) ^ (p - 1)
  have hind_eval : ∀ (x : Fin n → ZMod p) (i : Fin n),
      MvPolynomial.eval x (indPoly i) = if projModPToBits x i then (1 : ZMod p) else 0 := by
    intro x i
    simp only [indPoly, projModPToBits, map_sub, map_one, map_pow, MvPolynomial.eval_X]
    by_cases hx : x i = 1
    · have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
      simp [hx, zero_pow hp1]
    · have hne : x i - 1 ≠ 0 := sub_ne_zero.mpr hx
      rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
      simp [hx]
  have hind_deg : ∀ i : Fin n, (indPoly i).totalDegree ≤ p - 1 := by
    intro i
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have h1 : (MvPolynomial.X i - 1 : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X])
    simpa using Nat.mul_le_mul_left (p - 1) h1
  let g : Fin k → MvPolynomial (Fin n) (ZMod p) := fun r => MvPolynomial.aeval indPoly (f r)
  have hg_deg : ∀ r : Fin k, (g r).totalDegree ≤ Ddeg := by
    intro r
    change (MvPolynomial.aeval indPoly (f r)).totalDegree ≤ Ddeg
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine totalDegree_finset_sum_le _ _ Ddeg fun m hm => ?_
    rw [MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (totalDegree_finset_prod_le _ _).trans ?_
    have hsum_le : (∑ i : Fin n, (indPoly i ^ m i).totalDegree) ≤
        (p - 1) * (m.sum fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_right (m i) (hind_deg i)
    exact hsum_le.trans
      (Nat.mul_le_mul_left (p - 1) ((MvPolynomial.le_totalDegree hm).trans (hf r)))
  have hcomp : evalBool ∘ projModPToBits = fun x r => MvPolynomial.eval x (g r) := by
    funext x r
    simp only [Function.comp_apply, evalBool, g]
    rw [eval_aeval_comp]
    have hfun : (fun i : Fin n => if projModPToBits x i = true then (1 : ZMod p) else 0) =
        fun i : Fin n => MvPolynomial.eval x (indPoly i) := (funext (hind_eval x)).symm
    rw [hfun]
  have hDdeg : 1 ≤ Ddeg := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h1 : 1 ≤ p - 1 := by omega
    exact Nat.mul_pos h1 hd
  rw [PMF.map_comp, ← map_projModPToBits_uniformModP (p := p), PMF.map_comp, hcomp]
  exact lem_viola_d_list hDdeg hδ0 hδ1 hlen hDs g hg_deg

/-- **Corollary `cor:N_p-fool-polynomial`**: if `D` is a `δ`-biased distribution on
`Fin n → ZMod p` (`0 ≤ δ ≤ 1`), then `projModPToBits (pmfSumModP ((p - 1) * d) D)` fools every
`k`-tuple of degree-`≤ d` polynomials `f : Fin k → MvPolynomial (Fin n) (ZMod p)` on
`biasedNoise n p` (`N_p`) with statistical distance at most
`2 * √(p ^ k) * δ ^ (1 / 2 ^ ((p - 1) * d - 1))`. -/
theorem cor_Np_fool_polynomial {p n k d : ℕ} [Fact p.Prime] (hd : 1 ≤ d)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {D : PMF (Fin n → ZMod p)} (hD : IsSmallBiasModP δ D)
    (f : Fin k → MvPolynomial (Fin n) (ZMod p)) (hf : ∀ r : Fin k, (f r).totalDegree ≤ d) :
    let evalBool : BitString n → (Fin k → ZMod p) :=
      fun b r => MvPolynomial.eval (fun i => if b i then (1 : ZMod p) else 0) (f r)
    let Ddeg := (p - 1) * d
    dist (((pmfSumModP Ddeg D).map projModPToBits).map evalBool)
        ((biasedNoise n p).map evalBool) ≤
      2 * Real.sqrt ((p : ℝ) ^ k) * δ ^ ((2 : ℝ) ^ (-(Ddeg - 1 : ℤ))) := by
  intro evalBool Ddeg
  rw [pmfSumModP_eq_pmfSumModPList]
  exact cor_Np_fool_polynomial_list hd hδ0 hδ1 (Ds := List.replicate Ddeg D) List.length_replicate
    (fun X hX => by rw [List.mem_replicate.mp hX |>.2]; exact hD) f hf

/-- Conditioning a `δ`-biased distribution `D` on `Fin n → ZMod p` on a subset `S` of coordinates
preserves `(p^(#S + 1) * δ)`-bias on `Sᶜ` (the `ZMod p` analogue of `claim:bias-conditioning`). -/
theorem smallBiasModP_conditioning {p n : ℕ} [Fact p.Prime] {δ : ℝ} (hδ : 0 ≤ δ)
    {D : PMF (Fin n → ZMod p)} (hD : IsSmallBiasModP δ D)
    (S : Finset (Fin n)) (y : S → ZMod p) :
    let probY : ℝ := ∑ x with S.restrict x = y, (D x).toReal
    ∀ a : Fin n → ZMod p, a ≠ 0 → (∀ i ∈ S, a i = 0) →
      ‖∑ x with S.restrict x = y, (D x).toReal • omegaP (∑ i : Fin n, a i * x i)‖ ≤
        (p : ℝ) ^ (S.card + 1) * δ * probY := by
  classical
  intro probY a ha haS
  have hprob_nn : 0 ≤ probY := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  by_cases hbig : 1 ≤ (p : ℝ) ^ (S.card + 1) * δ
  · calc ‖∑ x with S.restrict x = y, (D x).toReal • omegaP (∑ i, a i * x i)‖
        ≤ ∑ x with S.restrict x = y, ‖(D x).toReal • omegaP (∑ i, a i * x i)‖ := norm_sum_le _ _
      _ = probY := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_omegaP, mul_one]
      _ ≤ (p : ℝ) ^ (S.card + 1) * δ * probY := by nlinarith
  · push Not at hbig
    let extC (c : S → ZMod p) : Fin n → ZMod p := fun i => if h : i ∈ S then c ⟨i, h⟩ else 0
    have hind : ∀ x : Fin n → ZMod p,
        (if S.restrict x = y then (1 : ℂ) else 0) =
          (((p : ℂ) ^ S.card)⁻¹) * ∑ c : S → ZMod p,
            starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * omegaP (∑ i : Fin n, extC c i * x i) := by
      intro x
      have hsum_c :
          ∑ c : S → ZMod p,
            starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * omegaP (∑ i : Fin n, extC c i * x i) =
          ∏ i : S, ∑ v : ZMod p, omegaP ((x i.1 - y i) * v) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have h1 : ∑ i : Fin n, extC c i * x i = ∑ i : S, c i * x i.1 := by
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [extC, hi]),
            ← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun i _ => by simp [extC, i.2]
        rw [h1, conj_omegaP, ← omegaP_add]
        have hprod_om : ∀ (T : Finset S),
            ∏ i ∈ T, omegaP ((x i.1 - y i) * c i) = omegaP (∑ i ∈ T, (x i.1 - y i) * c i) := by
          intro T
          induction T using Finset.cons_induction with
          | empty => simp [omegaP_zero]
          | cons i T hi ih => rw [Finset.prod_cons, Finset.sum_cons, omegaP_add, ih]
        rw [hprod_om Finset.univ]
        congr 1
        rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_c]
      simp_rw [sum_omegaP_mul]
      by_cases hxy : S.restrict x = y
      · simp only [hxy, ↓reduceIte]
        have hall : ∀ i : S, x i.1 - y i = 0 := fun i => sub_eq_zero.mpr (congrFun hxy i)
        simp only [hall, ↓reduceIte]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        exact (inv_mul_cancel₀
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))).symm
      · simp only [hxy, ↓reduceIte]
        have hex : ∃ i : S, x i.1 - y i ≠ 0 := by
          by_contra hall; push Not at hall
          exact hxy (funext fun i => sub_eq_zero.mp (hall i))
        obtain ⟨i, hi⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    have hprob_lb : ((p : ℝ) ^ (S.card + 1))⁻¹ ≤ probY := by
      have hprob_eq : (probY : ℂ) =
          (((p : ℂ) ^ S.card)⁻¹) * ∑ c : S → ZMod p,
            starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * biasModP D (extC c) := by
        calc (probY : ℂ)
            = ∑ x : Fin n → ZMod p,
                (D x).toReal • (if S.restrict x = y then (1 : ℂ) else 0) := by
              rw [Complex.ofReal_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp [Complex.real_smul]
          _ = ∑ x : Fin n → ZMod p, (D x).toReal •
                ((((p : ℂ) ^ S.card)⁻¹) * ∑ c : S → ZMod p,
                  starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * omegaP (∑ i, extC c i * x i)) :=
              Finset.sum_congr rfl fun x _ => congrArg _ (hind x)
          _ = (((p : ℂ) ^ S.card)⁻¹) * ∑ c : S → ZMod p,
                starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * biasModP D (extC c) := by
              simp only [biasModP_eq_sum, Complex.real_smul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              refine Finset.sum_congr rfl fun x _ => by ring
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : S → ZMod p))] at hprob_eq
      have h0_c : extC 0 = 0 := by funext i; simp [extC]
      have h0_term : starRingEnd ℂ (omegaP (∑ i : S, (0 : S → ZMod p) i * y i)) *
          biasModP D (extC 0) = 1 := by
        rw [h0_c]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, omegaP_zero, map_one,
          biasModP_eq_sum, Complex.real_smul, mul_one, ← Complex.ofReal_sum,
          Cslib.Probability.PMF.sum_toReal, Complex.ofReal_one]
      rw [h0_term] at hprob_eq
      have hrest_norm :
          ‖∑ c ∈ Finset.univ.erase (0 : S → ZMod p),
            starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * biasModP D (extC c)‖ ≤
          (p : ℝ) ^ S.card * δ := by
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _c ∈ Finset.univ.erase (0 : S → ZMod p), δ := by
              refine Finset.sum_le_sum fun c hc => ?_
              rw [norm_mul, Complex.norm_conj, norm_omegaP, one_mul]
              have hc_ne : extC c ≠ 0 := by
                intro h0
                apply (Finset.mem_erase.mp hc).1
                funext i
                have hi := congrFun h0 i.1
                simpa [extC, i.2] using hi
              exact hD (extC c) hc_ne
          _ ≤ (p : ℝ) ^ S.card * δ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ hδ
              have hcard : (Finset.univ.erase (0 : S → ZMod p)).card ≤ p ^ S.card := by
                refine (Finset.card_le_univ _).trans_eq ?_
                simp [ZMod.card]
              exact_mod_cast hcard
      have hre_lb : 1 - (p : ℝ) ^ S.card * δ ≤
          (1 + ∑ c ∈ Finset.univ.erase (0 : S → ZMod p),
            starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * biasModP D (extC c)).re := by
        have h1 := Complex.re_le_norm (-(∑ c ∈ Finset.univ.erase (0 : S → ZMod p),
          starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * biasModP D (extC c)))
        rw [norm_neg, Complex.neg_re] at h1
        simp only [Complex.add_re, Complex.one_re]; linarith
      have hprob_re : probY = ((p : ℝ) ^ S.card)⁻¹ *
          (1 + ∑ c ∈ Finset.univ.erase (0 : S → ZMod p),
            starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * biasModP D (extC c)).re := by
        have h := congrArg Complex.re hprob_eq
        rw [Complex.ofReal_re] at h
        rw [h]
        have hcast : (((p : ℂ) ^ S.card)⁻¹) = ((((p : ℝ) ^ S.card)⁻¹ : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hprob_re]
      have hδ_small : (p : ℝ) ^ S.card * δ ≤ 1 - (p : ℝ)⁻¹ := by
        have h1 : (p : ℝ) ^ S.card * δ < (p : ℝ)⁻¹ := by
          rw [pow_succ] at hbig
          rw [← one_div, lt_div_iff₀ hp_pos]; linarith
        have h2 : (p : ℝ)⁻¹ ≤ 1 - (p : ℝ)⁻¹ := by
          have : 2 * (p : ℝ)⁻¹ ≤ 1 := by
            rw [mul_inv_le_iff₀ hp_pos]; linarith
          linarith
        linarith
      calc ((p : ℝ) ^ (S.card + 1))⁻¹
          = ((p : ℝ) ^ S.card)⁻¹ * (p : ℝ)⁻¹ := by rw [pow_succ, mul_inv]
        _ ≤ ((p : ℝ) ^ S.card)⁻¹ * (1 - (p : ℝ) ^ S.card * δ) := by
            gcongr
            have h2 : (p : ℝ)⁻¹ ≤ 1 - (p : ℝ)⁻¹ := by
              have : 2 * (p : ℝ)⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hp_pos]; linarith
              linarith
            linarith
        _ ≤ ((p : ℝ) ^ S.card)⁻¹ *
              (1 + ∑ c ∈ Finset.univ.erase (0 : S → ZMod p),
                starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * biasModP D (extC c)).re := by
            gcongr
    have hnum_ub : ‖∑ x with S.restrict x = y,
        (D x).toReal • omegaP (∑ i : Fin n, a i * x i)‖ ≤ δ := by
      have hnum_eq :
          ∑ x with S.restrict x = y, (D x).toReal • omegaP (∑ i : Fin n, a i * x i) =
            (((p : ℂ) ^ S.card)⁻¹) * ∑ c : S → ZMod p,
              starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * biasModP D (a + extC c) := by
        calc ∑ x with S.restrict x = y, (D x).toReal • omegaP (∑ i, a i * x i)
            = ∑ x : Fin n → ZMod p, (D x).toReal • (omegaP (∑ i, a i * x i) *
                if S.restrict x = y then (1 : ℂ) else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          _ = ∑ x : Fin n → ZMod p, (D x).toReal • (omegaP (∑ i, a i * x i) *
                ((((p : ℂ) ^ S.card)⁻¹) * ∑ c : S → ZMod p,
                  starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * omegaP (∑ i, extC c i * x i))) :=
              Finset.sum_congr rfl fun x _ => congrArg _ (congrArg _ (hind x))
          _ = (((p : ℂ) ^ S.card)⁻¹) * ∑ c : S → ZMod p,
                starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * biasModP D (a + extC c) := by
              simp only [biasModP_eq_sum, Complex.real_smul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              refine Finset.sum_congr rfl fun x _ => ?_
              have hadd : omegaP (∑ i, (a + extC c) i * x i) =
                  omegaP (∑ i, a i * x i) * omegaP (∑ i, extC c i * x i) := by
                rw [← omegaP_add]; congr 1
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
              rw [hadd]; ring
      rw [hnum_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      calc ((p : ℝ) ^ S.card)⁻¹ *
            ∑ c : S → ZMod p,
              ‖starRingEnd ℂ (omegaP (∑ i : S, c i * y i)) * biasModP D (a + extC c)‖
          ≤ ((p : ℝ) ^ S.card)⁻¹ * ∑ _c : S → ZMod p, δ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity)
            rw [norm_mul, Complex.norm_conj, norm_omegaP, one_mul]
            have hne : a + extC c ≠ 0 := by
              intro h0
              apply ha
              funext i
              by_cases hi : i ∈ S
              · exact haS i hi
              · have h := congrFun h0 i
                simpa [extC, hi] using h
            exact hD (a + extC c) hne
        _ = δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe,
              nsmul_eq_mul, Nat.cast_pow]
            field_simp
    have hmul : 1 ≤ (p : ℝ) ^ (S.card + 1) * probY := by
      have := mul_le_mul_of_nonneg_left hprob_lb
        (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (S.card + 1))
      rwa [mul_inv_cancel₀ (by positivity)] at this
    calc ‖∑ x with S.restrict x = y, (D x).toReal • omegaP (∑ i, a i * x i)‖
        ≤ δ := hnum_ub
      _ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * ((p : ℝ) ^ (S.card + 1) * probY) := mul_le_mul_of_nonneg_left hmul hδ
      _ = (p : ℝ) ^ (S.card + 1) * δ * probY := by ring

end Papers.arxiv_2506_01832
