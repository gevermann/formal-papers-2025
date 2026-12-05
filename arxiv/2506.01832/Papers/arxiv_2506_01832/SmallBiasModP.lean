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

public import Papers.arxiv_2506_01832.SmallBiasTools
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-bias distributions and AGHP generators over `𝔽_p`, plus directional derivatives

This module establishes the foundational `ZMod p` character and polynomial tools used in
`ViolaPoly.lean` to prove Viola's theorem (`lem:viola-d`) and `cor:N_p-fool-polynomial`:

* `omegaP`, `biasModP`, `IsSmallBiasModP`: additive characters `ω_p(a) = exp(2πi a / p)` and
  `ε`-biased distributions on `Fin n → ZMod p`.
* `pmfAddModP`, `pmfSumModPList`, `pmfSumModP`, `uniformModP`: independent mod-`p` sums and
  uniform distribution on `Fin n → ZMod p`.
* `exists_smallBiasModP_generator`: explicit AGHP powering generator over `GF(p^r)` sampled from
  uniform bits `BitString s` achieving `(n / p^r + p^(2r) / 2^s)`-bias on `Fin n → ZMod p`.
* `eval_aeval_shift` and `totalDegree_shift_sub_le`: directional derivative `f(x + v) - f(x)` drops
  total degree by at least `1`.
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.Probability Finset MvPolynomial
open scoped BigOperators Cslib.Probability.PMF

/-! ### Additive characters and small-bias distributions over `ZMod p` -/

/-- The primitive `p`-th root of unity `ω_p(a) = exp(2πi · a.val / p)` for `a : ZMod p`. -/
@[expose] noncomputable def omegaP {p : ℕ} (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℝ) / (p : ℝ))

/-- `ω_p(0) = 1`. -/
theorem omegaP_zero {p : ℕ} : omegaP (0 : ZMod p) = 1 := by
  simp [omegaP]

/-- `‖ω_p(a)‖ = 1`. -/
theorem norm_omegaP {p : ℕ} (a : ZMod p) : ‖omegaP a‖ = 1 := by
  unfold omegaP
  have harg : 2 * Real.pi * Complex.I * (a.val : ℝ) / (p : ℝ) =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- `ω_p(a + b) = ω_p(a) * ω_p(b)` for `[NeZero p]`. -/
theorem omegaP_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    omegaP (a + b) = omegaP a * omegaP b := by
  unfold omegaP
  rw [← Complex.exp_add]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hval : ((a + b).val : ℕ) = (a.val + b.val) % p := ZMod.val_add a b
  let q : ℕ := (a.val + b.val) / p
  have heq : (2 * Real.pi * Complex.I * ((a + b).val : ℝ) / (p : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I * (a.val : ℝ) / (p : ℝ) +
        2 * Real.pi * Complex.I * (b.val : ℝ) / (p : ℝ)) +
      ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hnat : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (p : ℂ) * (q : ℂ) := by
      have h1 : (a + b).val + p * q = a.val + b.val := by
        rw [hval]; dsimp [q]; linarith [Nat.div_add_mod (a.val + b.val) p]
      have h2 : ((a + b).val : ℂ) + (p : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
        exact_mod_cast h1
      linear_combination h2
    push_cast
    rw [hnat]
    field_simp [hp]
    ring
  rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `star (ω_p(a)) = ω_p(-a)` for `[NeZero p]`. -/
theorem conj_omegaP {p : ℕ} [NeZero p] (a : ZMod p) :
    starRingEnd ℂ (omegaP a) = omegaP (-a) := by
  have hmul : omegaP a * omegaP (-a) = 1 := by
    rw [← omegaP_add, add_neg_cancel, omegaP_zero]
  have hmul' : omegaP a * starRingEnd ℂ (omegaP a) = 1 := by
    rw [Complex.mul_conj', norm_omegaP]; simp
  have hne : omegaP a ≠ 0 := fun h => by
    have := norm_omegaP a; rw [h, norm_zero] at this; norm_num at this
  exact mul_left_cancel₀ hne (hmul'.trans hmul.symm)

/-- Orthogonality of `ω_p`: `∑_{a : ZMod p} ω_p(c * a) = if c = 0 then p else 0` for prime `p`. -/
theorem sum_omegaP_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    ∑ a : ZMod p, omegaP (c * a) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [omegaP_zero, ZMod.card]
  · simp only [hc, ↓reduceIte]
    have hshift : ∑ a : ZMod p, omegaP (c * a) = omegaP c * ∑ a : ZMod p, omegaP (c * a) := by
      rw [Finset.mul_sum]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft (1 : ZMod p))]
      refine Finset.sum_congr rfl fun a _ => ?_
      change omegaP (c * (1 + a)) = omegaP c * omegaP (c * a)
      rw [mul_add, mul_one, omegaP_add]
    have hne1 : omegaP c ≠ 1 := by
      intro h1
      unfold omegaP at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have harg : (c.val : ℝ) / (p : ℝ) = (k : ℝ) := by
        have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hceq : (((c.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
            ((k : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; linear_combination hk
        exact Complex.ofReal_injective (mul_right_cancel₀ hI hceq)
      have hc_lt : (c.val : ℝ) < (p : ℝ) := by exact_mod_cast c.val_lt
      have hc_pos : 0 < (c.val : ℝ) := by
        have hne0 : c.val ≠ 0 := fun h => hc ((ZMod.val_eq_zero c).mp h)
        exact_mod_cast Nat.pos_of_ne_zero hne0
      have h0 : (0 : ℝ) < (k : ℝ) := by rw [← harg]; positivity
      have hlt1 : (k : ℝ) < 1 := by rw [← harg]; exact (div_lt_one hp0).mpr hc_lt
      have hk1 : (1 : ℤ) ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast h0
        omega
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have h0 : (1 - omegaP c) * ∑ a : ZMod p, omegaP (c * a) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1.symm)

/-- Orthogonality of characters on `Fin n → ZMod p`. -/
theorem sum_omegaP_dotProduct {p n : ℕ} [Fact p.Prime] (a : Fin n → ZMod p) :
    ∑ x : Fin n → ZMod p, omegaP (∑ i : Fin n, a i * x i) =
      if a = 0 then ((p : ℂ) ^ n) else 0 := by
  have hprod : ∑ x : Fin n → ZMod p, omegaP (∑ i : Fin n, a i * x i) =
      ∏ i : Fin n, ∑ y : ZMod p, omegaP (a i * y) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp [omegaP_zero]
    | cons i s hi ih =>
      rw [Finset.sum_cons, omegaP_add, Finset.prod_cons, ih]
  rw [hprod]
  simp_rw [sum_omegaP_mul]
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    have hex : ∃ i : Fin n, a i ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Bias of a distribution `D` on `Fin n → ZMod p` at a linear test `a : Fin n → ZMod p`. -/
@[expose] noncomputable def biasModP {p n : ℕ} [NeZero p] (D : PMF (Fin n → ZMod p))
    (a : Fin n → ZMod p) : ℂ :=
  ∑ x : Fin n → ZMod p, (D x).toReal • omegaP (∑ i : Fin n, a i * x i)

/-- A distribution `D` on `Fin n → ZMod p` is `ε`-biased if `‖biasModP D a‖ ≤ ε` for every
`a ≠ 0`. -/
@[expose] def IsSmallBiasModP {p n : ℕ} [NeZero p] (ε : ℝ) (D : PMF (Fin n → ZMod p)) : Prop :=
  ∀ a : Fin n → ZMod p, a ≠ 0 → ‖biasModP D a‖ ≤ ε

/-- Independent sum mod `p` of two distributions on `Fin n → ZMod p`. -/
@[expose] noncomputable def pmfAddModP {p n : ℕ} (X Y : PMF (Fin n → ZMod p)) :
    PMF (Fin n → ZMod p) :=
  X.bind fun x => Y.map fun y => x + y

/-- Independent sum mod `p` of a list of independent distributions on `Fin n → ZMod p`. -/
@[expose] noncomputable def pmfSumModPList {p n : ℕ} [NeZero p] :
    List (PMF (Fin n → ZMod p)) → PMF (Fin n → ZMod p)
  | [] => PMF.pure 0
  | D :: Ds => pmfAddModP (pmfSumModPList Ds) D

/-- Independent sum of `d` copies of a distribution `D` on `Fin n → ZMod p`. -/
@[expose] noncomputable def pmfSumModP {p n : ℕ} [NeZero p] :
    ℕ → PMF (Fin n → ZMod p) → PMF (Fin n → ZMod p)
  | 0, _ => PMF.pure 0
  | d + 1, D => pmfAddModP (pmfSumModP d D) D

/-- `pmfSumModP d D` coincides with `pmfSumModPList (List.replicate d D)`. -/
theorem pmfSumModP_eq_pmfSumModPList {p n : ℕ} [NeZero p] (d : ℕ)
    (D : PMF (Fin n → ZMod p)) :
    pmfSumModP d D = pmfSumModPList (List.replicate d D) := by
  induction d with
  | zero => rfl
  | succ d ih => simp [pmfSumModP, List.replicate_succ, pmfSumModPList, ih]

/-- Uniform distribution on `Fin n → ZMod p`. -/
@[expose] noncomputable def uniformModP (p n : ℕ) [NeZero p] : PMF (Fin n → ZMod p) :=
  PMF.uniformOfFintype (Fin n → ZMod p)

/-- Sum expansion of `biasModP`. -/
theorem biasModP_eq_sum {p n : ℕ} [NeZero p] (D : PMF (Fin n → ZMod p))
    (a : Fin n → ZMod p) :
    biasModP D a = ∑ x : Fin n → ZMod p, (D x).toReal • omegaP (∑ i : Fin n, a i * x i) := rfl

/-- Bind-map expansion of `pmfAddModP`. -/
theorem pmfAddModP_eq_bind {p n : ℕ} (X Y : PMF (Fin n → ZMod p)) :
    pmfAddModP X Y = X.bind fun x => Y.map fun y => x + y := rfl

/-- Empty-list case of `pmfSumModPList`. -/
theorem pmfSumModPList_nil {p n : ℕ} [NeZero p] :
    pmfSumModPList (p := p) (n := n) [] = PMF.pure 0 := rfl

/-- Cons case of `pmfSumModPList`. -/
theorem pmfSumModPList_cons {p n : ℕ} [NeZero p] (D : PMF (Fin n → ZMod p))
    (Ds : List (PMF (Fin n → ZMod p))) :
    pmfSumModPList (D :: Ds) = pmfAddModP (pmfSumModPList Ds) D := rfl

/-- Zero case of `pmfSumModP`. -/
theorem pmfSumModP_zero {p n : ℕ} [NeZero p] (D : PMF (Fin n → ZMod p)) :
    pmfSumModP 0 D = PMF.pure 0 := rfl

/-- Successor case of `pmfSumModP`. -/
theorem pmfSumModP_succ {p n : ℕ} [NeZero p] (d : ℕ) (D : PMF (Fin n → ZMod p)) :
    pmfSumModP (d + 1) D = pmfAddModP (pmfSumModP d D) D := rfl

/-- Characterization of `uniformModP p n` as `PMF.uniformOfFintype`. -/
theorem uniformModP_eq_uniformOfFintype (p n : ℕ) [NeZero p] :
    uniformModP p n = PMF.uniformOfFintype (Fin n → ZMod p) := rfl

/-! ### Explicit `ε`-biased generator over `ZMod p` from uniform bits -/

/-- Sampling an `ε`-biased distribution on `Fin n → ZMod p` from uniform bits via AGHP powering
over `GaloisField p r`: for any prime `p`, `n, r, s : ℕ` with `r ≥ 1` and `p^(2r) ≤ 2^s`,
there is a generator `g : BitString s → (Fin n → ZMod p)` whose output is
`(n / p ^ r + p ^ (2 * r) / 2 ^ s)`-biased. -/
theorem exists_smallBiasModP_generator {p : ℕ} [Fact p.Prime] (n r s : ℕ) (hr : 1 ≤ r)
    (_hs : p ^ (2 * r) ≤ 2 ^ s) :
    ∃ g : BitString s → (Fin n → ZMod p),
      IsSmallBiasModP (((n : ℝ) / (p : ℝ) ^ r) + ((p : ℝ) ^ (2 * r) / (2 : ℝ) ^ s))
        ((uniformBits s).map g) := by
  classical
  have : NeZero r := ⟨by omega⟩
  let F := GaloisField p r
  let _ : Fintype F := Fintype.ofFinite _
  have hcardF : Fintype.card F = p ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r (by omega)
  have hrank : Module.finrank (ZMod p) F = r := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [ZMod.card, hcardF] at h
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt h.symm
  let bF := Module.finBasis (ZMod p) F
  let φ : F →ₗ[ZMod p] ZMod p :=
    (bF.coord ⟨0, by rw [hrank]; omega⟩)
  have hφ_surj : Function.Surjective φ := by
    intro c
    refine ⟨c • bF ⟨0, by rw [hrank]; omega⟩, ?_⟩
    simp [φ]
  let powMap : F × F → (Fin n → ZMod p) := fun xy i => φ (xy.2 * xy.1 ^ (i : ℕ))
  have hpow_bias : ∀ a : Fin n → ZMod p, a ≠ 0 →
      ‖biasModP ((PMF.uniformOfFintype (F × F)).map powMap) a‖ ≤ (n : ℝ) / (p : ℝ) ^ r := by
    intro a ha
    have hsum_eq :
        biasModP ((PMF.uniformOfFintype (F × F)).map powMap) a =
          ((Fintype.card F : ℂ) ^ 2)⁻¹ *
            ∑ x : F, ∑ y : F,
              omegaP (φ (y * ∑ i : Fin n, algebraMap (ZMod p) F (a i) * x ^ (i : ℕ))) := by
      simp only [biasModP]
      have hmap : ∑ z : Fin n → ZMod p,
            (((PMF.uniformOfFintype (F × F)).map powMap) z).toReal •
              omegaP (∑ i : Fin n, a i * z i) =
          ∑ xy : F × F, ((PMF.uniformOfFintype (F × F)) xy).toReal •
              omegaP (∑ i : Fin n, a i * powMap xy i) := by
        have hterm : ∀ z : Fin n → ZMod p,
            (((PMF.uniformOfFintype (F × F)).map powMap) z).toReal •
              omegaP (∑ i : Fin n, a i * z i) =
            ∑ xy : F × F,
              (if z = powMap xy then ((PMF.uniformOfFintype (F × F)) xy).toReal else 0) •
                omegaP (∑ i : Fin n, a i * z i) := by
          intro z
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun xy _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]),
            Finset.sum_smul]
          refine Finset.sum_congr rfl fun xy _ => ?_
          split_ifs <;> simp
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [Finset.sum_eq_single (powMap xy)]
        · simp
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmap, Fintype.sum_prod_type]
      have hunif : ∀ xy : F × F,
          ((PMF.uniformOfFintype (F × F)) xy).toReal = ((Fintype.card F : ℝ) ^ 2)⁻¹ := by
        intro xy
        simp [PMF.uniformOfFintype_apply, Fintype.card_prod, sq]
      simp_rw [hunif, Complex.real_smul, ← Finset.mul_sum]
      congr 1
      · push_cast; rfl
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        congr 1
        have hlin : ∑ i : Fin n, a i * φ (y * x ^ (i : ℕ)) =
            φ (y * ∑ i : Fin n, algebraMap (ZMod p) F (a i) * x ^ (i : ℕ)) := by
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsmul : y * (algebraMap (ZMod p) F (a i) * x ^ (i : ℕ)) =
              a i • (y * x ^ (i : ℕ)) := by
            rw [Algebra.smul_def]; ring
          rw [hsmul, map_smul, smul_eq_mul]
        exact hlin
    rw [hsum_eq]
    let P : Polynomial F :=
      ∑ i : Fin n, Polynomial.C (algebraMap (ZMod p) F (a i)) * Polynomial.X ^ (i : ℕ)
    have hP_ne : P ≠ 0 := by
      have hex : ∃ i : Fin n, a i ≠ 0 := by
        by_contra hall; push Not at hall; exact ha (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      intro h0
      have hc : (Polynomial.lcoeff F i₀.1) P = 0 := by rw [h0, map_zero]
      rw [show P = ∑ i : Fin n,
          Polynomial.C (algebraMap (ZMod p) F (a i)) * Polynomial.X ^ (i : ℕ) from rfl,
        map_sum] at hc
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      rw [Finset.sum_eq_single i₀] at hc
      · simp only [↓reduceIte, mul_one] at hc
        exact hi₀ ((RingHom.injective (algebraMap (ZMod p) F)) (by simpa using hc))
      · intro i _ hi
        have hne : i₀.1 ≠ i.1 := fun h => hi (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hinner : ∀ x : F,
        ∑ y : F, omegaP (φ (y * ∑ i : Fin n, algebraMap (ZMod p) F (a i) * x ^ (i : ℕ))) =
          if P.eval x = 0 then (Fintype.card F : ℂ) else 0 := by
      intro x
      have heval : ∑ i : Fin n, algebraMap (ZMod p) F (a i) * x ^ (i : ℕ) = P.eval x := by
        change _ = Polynomial.evalRingHom x P
        simp [P, map_sum]
      rw [heval]
      by_cases hx : P.eval x = 0
      · simp only [hx, ↓reduceIte, mul_zero, map_zero, omegaP_zero, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
      · simp only [hx, ↓reduceIte]
        let ψ : F →+ ZMod p :=
          { toFun := fun y => φ (y * P.eval x)
            map_zero' := by simp
            map_add' := fun y₁ y₂ => by rw [add_mul, map_add] }
        have hψ_surj : Function.Surjective ψ := fun c => by
          obtain ⟨u, hu⟩ := hφ_surj c
          exact ⟨u * (P.eval x)⁻¹, by simp [ψ, mul_assoc, inv_mul_cancel₀ hx, hu]⟩
        obtain ⟨y₀, hy₀⟩ := hψ_surj 1
        have hshift : ∑ y : F, omegaP (ψ y) = omegaP (1 : ZMod p) * ∑ y : F, omegaP (ψ y) := by
          rw [Finset.mul_sum]
          conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft y₀)]
          refine Finset.sum_congr rfl fun y _ => ?_
          change omegaP (ψ (y₀ + y)) = omegaP (1 : ZMod p) * omegaP (ψ y)
          rw [map_add, hy₀, omegaP_add]
        have hne1 : omegaP (1 : ZMod p) ≠ 1 := by
          have hs := sum_omegaP_mul (p := p) 1
          simp only [one_ne_zero, ↓reduceIte] at hs
          intro h1
          have hall : ∀ c : ZMod p, omegaP c = 1 := by
            intro c
            have hc : c = (c.val : ℕ) • (1 : ZMod p) := by simp
            rw [hc]
            induction c.val with
            | zero => simp [omegaP_zero]
            | succ m ih => rw [add_nsmul, one_nsmul, omegaP_add, ih, h1, mul_one]
          simp_rw [one_mul, hall] at hs
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hs
          exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hs
        have h0 : (1 - omegaP (1 : ZMod p)) * ∑ y : F, omegaP (ψ y) = 0 := by
          linear_combination hshift
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne1.symm)
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, norm_mul, norm_inv, norm_pow,
      norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hroots : (Finset.univ.filter fun x : F => P.eval x = 0).card ≤ n := by
      have hdeg : P.natDegree ≤ n := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le n, fun i _ => ?_⟩
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt i.2)
      refine (Polynomial.card_le_degree_of_subset_roots (p := P) ?_).trans hdeg
      intro x hx
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      exact (Finset.mem_filter.mp hx).2
    have hcard_pos : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    rw [hcardF, Nat.cast_pow]
    have hr_le : ((Finset.univ.filter fun x : F => P.eval x = 0).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hroots
    have hsimp : (((p : ℝ) ^ r) ^ 2)⁻¹ *
        (((Finset.univ.filter fun x : F => P.eval x = 0).card : ℝ) * (p : ℝ) ^ r) =
        ((Finset.univ.filter fun x : F => P.eval x = 0).card : ℝ) / (p : ℝ) ^ r := by
      field_simp
    rw [hsimp]
    exact div_le_div_of_nonneg_right hr_le (by positivity)
  let M : ℕ := Fintype.card (F × F)
  have hM_eq : M = p ^ (2 * r) := by
    simp only [M, Fintype.card_prod, hcardF, ← pow_add, two_mul]
  have hM_pos : 0 < M := by rw [hM_eq]; exact pow_pos (Fact.out : p.Prime).pos _
  let eF : Fin M ≃ F × F := (Fintype.equivFin (F × F)).symm
  let eS : BitString s ≃ Fin (2 ^ s) := Fintype.equivFinOfCardEq (by simp)
  let sample : BitString s → F × F := fun u => eF ⟨(eS u).1 % M, Nat.mod_lt _ hM_pos⟩
  have hdist_sample : dist ((uniformBits s).map sample) (PMF.uniformOfFintype (F × F)) ≤
      ((p : ℝ) ^ (2 * r) / (2 : ℝ) ^ s) / 2 := by
    let Q : ℕ := 2 ^ s / M
    let R : ℕ := 2 ^ s % M
    have hdiv : 2 ^ s = M * Q + R := (Nat.div_add_mod (2 ^ s) M).symm
    have hR_lt : R < M := Nat.mod_lt _ hM_pos
    have hcnt : ∀ xy : F × F,
        (Finset.univ.filter fun u : BitString s => sample u = xy).card =
          if (eF.symm xy).1 < R then Q + 1 else Q := by
      intro xy
      set k := (eF.symm xy).1
      have hk : k < M := (eF.symm xy).2
      have hbij :
          (Finset.univ.filter fun u : BitString s => sample u = xy).card =
            (Finset.univ.filter fun j : Fin (2 ^ s) => j.1 % M = k).card := by
        refine Finset.card_bij (fun u _ => eS u) ?_ (fun _ _ _ _ h => eS.injective h) ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          have := congrArg (fun z => (eF.symm z).1) hu
          simpa [sample, k] using this
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨eS.symm j, ?_, eS.apply_symm_apply j⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sample, Equiv.apply_symm_apply]
          apply eF.symm.injective
          ext; simpa [k] using hj
      rw [hbij]
      let cnt := if k < R then Q + 1 else Q
      have hbij2 :
          (Finset.univ.filter fun j : Fin (2 ^ s) => j.1 % M = k).card =
            Fintype.card (Fin cnt) := by
        refine Finset.card_bij
          (fun j hj => ⟨j.1 / M, by
            have hmod : j.1 % M = k := (Finset.mem_filter.mp hj).2
            have hjlt : j.1 < 2 ^ s := j.2
            have hdecomp := Nat.div_add_mod j.1 M
            dsimp [cnt]
            split_ifs with hkr
            · by_contra hge; push Not at hge
              have h1 : M * (Q + 1) ≤ M * (j.1 / M) := Nat.mul_le_mul_left M hge
              have h2 : M * (Q + 1) = M * Q + M := by ring
              omega
            · by_contra hge; push Not at hge
              have h1 : M * Q ≤ M * (j.1 / M) := Nat.mul_le_mul_left M hge
              omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro j₁ hj₁ j₂ hj₂ heq
          have hq : j₁.1 / M = j₂.1 / M := congrArg Fin.val heq
          have hm1 : j₁.1 % M = k := (Finset.mem_filter.mp hj₁).2
          have hm2 : j₂.1 % M = k := (Finset.mem_filter.mp hj₂).2
          ext
          have h1 := Nat.div_add_mod j₁.1 M
          have h2 := Nat.div_add_mod j₂.1 M
          rw [hq, hm1] at h1
          rw [hm2] at h2
          omega
        · intro q _
          have hlt : M * q.1 + k < 2 ^ s := by
            have hqlt : q.1 < cnt := q.2
            dsimp [cnt] at hqlt
            split_ifs at hqlt with hkr
            · have : M * q.1 ≤ M * Q := Nat.mul_le_mul_left M (by omega)
              omega
            · have : M * (q.1 + 1) ≤ M * Q := Nat.mul_le_mul_left M (by omega)
              have : M * q.1 + M ≤ M * Q := by linarith
              omega
          refine ⟨⟨M * q.1 + k, hlt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
          · ext
            simp only
            rw [Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hk, add_zero]
      rw [hbij2, Fintype.card_fin]
    rw [Cslib.Probability.PMF.dist_eq]
    have hterm : ∀ xy : F × F,
        |(((uniformBits s).map sample) xy).toReal - ((PMF.uniformOfFintype (F × F)) xy).toReal| ≤
          (1 : ℝ) / (2 : ℝ) ^ s := by
      intro xy
      have hpr : (((uniformBits s).map sample) xy).toReal =
          ((if (eF.symm xy).1 < R then Q + 1 else Q : ℕ) : ℝ) / (2 : ℝ) ^ s := by
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun u _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
          Fintype.card_bool,
          Fintype.card_fin, eq_comm (a := xy)]
        simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero]
        rw [← Finset.sum_filter, Finset.sum_const, hcnt xy, nsmul_eq_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
      have hu : ((PMF.uniformOfFintype (F × F)) xy).toReal = (M : ℝ)⁻¹ := by
        simp [M, PMF.uniformOfFintype_apply]
      rw [hpr, hu]
      have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      have hdiv_r : (2 : ℝ) ^ s = (M : ℝ) * (Q : ℝ) + (R : ℝ) := by exact_mod_cast hdiv
      have hR_lt_r : (R : ℝ) < (M : ℝ) := by exact_mod_cast hR_lt
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      rw [abs_le]
      split_ifs
      · push_cast
        constructor
        · have hpos : (0 : ℝ) ≤ ((Q : ℝ) + 1) / (2 : ℝ) ^ s - (M : ℝ)⁻¹ := by
            rw [sub_nonneg, inv_eq_one_div, div_le_div_iff₀ hM_pos_r h2s_pos]
            nlinarith
          linarith [div_nonneg zero_le_one h2s_pos.le]
        · rw [sub_le_iff_le_add]
          have hdiff : ((Q : ℝ) + 1) / (2 : ℝ) ^ s - (M : ℝ)⁻¹ =
              ((M : ℝ) - (R : ℝ)) / ((M : ℝ) * (2 : ℝ) ^ s) := by
            field_simp [hM_pos_r.ne', h2s_pos.ne']; linarith
          have hle : ((M : ℝ) - (R : ℝ)) / ((M : ℝ) * (2 : ℝ) ^ s) ≤ 1 / (2 : ℝ) ^ s := by
            rw [div_le_div_iff₀ (mul_pos hM_pos_r h2s_pos) h2s_pos]; nlinarith
          linarith
      · constructor
        · have hdiff : (Q : ℝ) / (2 : ℝ) ^ s - (M : ℝ)⁻¹ =
              -(R : ℝ) / ((M : ℝ) * (2 : ℝ) ^ s) := by
            field_simp [hM_pos_r.ne', h2s_pos.ne']; linarith
          rw [hdiff, neg_div, neg_le_neg_iff,
            div_le_div_iff₀ (mul_pos hM_pos_r h2s_pos) h2s_pos]
          nlinarith
        · have hnp : (Q : ℝ) / (2 : ℝ) ^ s - (M : ℝ)⁻¹ ≤ 0 := by
            rw [sub_nonpos, inv_eq_one_div, div_le_div_iff₀ h2s_pos hM_pos_r]
            nlinarith
          linarith [div_nonneg zero_le_one h2s_pos.le]
    calc (∑ xy : F × F, |(((uniformBits s).map sample) xy).toReal -
            ((PMF.uniformOfFintype (F × F)) xy).toReal|) / 2
        ≤ (∑ _xy : F × F, (1 : ℝ) / (2 : ℝ) ^ s) / 2 := by
          gcongr; exact hterm _
      _ = (M : ℝ) / (2 : ℝ) ^ s / 2 := by simp [M, div_eq_mul_inv]
      _ = ((p : ℝ) ^ (2 * r) / (2 : ℝ) ^ s) / 2 := by rw [hM_eq, Nat.cast_pow]
  refine ⟨powMap ∘ sample, fun a ha => ?_⟩
  have hshift :
      ‖biasModP ((uniformBits s).map (powMap ∘ sample)) a -
        biasModP ((PMF.uniformOfFintype (F × F)).map powMap) a‖ ≤
      2 * dist ((uniformBits s).map (powMap ∘ sample))
        ((PMF.uniformOfFintype (F × F)).map powMap) := by
    simp only [biasModP, ← Finset.sum_sub_distrib]
    calc ‖∑ z : Fin n → ZMod p,
            ((((uniformBits s).map (powMap ∘ sample)) z).toReal • omegaP (∑ i, a i * z i) -
             (((PMF.uniformOfFintype (F × F)).map powMap) z).toReal •
               omegaP (∑ i, a i * z i))‖
        ≤ ∑ z : Fin n → ZMod p,
            ‖(((uniformBits s).map (powMap ∘ sample)) z).toReal • omegaP (∑ i, a i * z i) -
             (((PMF.uniformOfFintype (F × F)).map powMap) z).toReal •
               omegaP (∑ i, a i * z i)‖ :=
          norm_sum_le _ _
      _ = ∑ z : Fin n → ZMod p,
            |(((uniformBits s).map (powMap ∘ sample)) z).toReal -
             (((PMF.uniformOfFintype (F × F)).map powMap) z).toReal| := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, norm_omegaP, mul_one]
      _ = 2 * dist ((uniformBits s).map (powMap ∘ sample))
            ((PMF.uniformOfFintype (F × F)).map powMap) := by
          rw [Cslib.Probability.PMF.dist_eq]; ring
  have hdist_out_half :
      dist ((uniformBits s).map (powMap ∘ sample)) ((PMF.uniformOfFintype (F × F)).map powMap) ≤
        ((p : ℝ) ^ (2 * r) / (2 : ℝ) ^ s) / 2 := by
    rw [← PMF.map_comp]
    exact (Cslib.Probability.PMF.dist_map_le _ _ powMap).trans hdist_sample
  calc ‖biasModP ((uniformBits s).map (powMap ∘ sample)) a‖
      = ‖(biasModP ((uniformBits s).map (powMap ∘ sample)) a -
          biasModP ((PMF.uniformOfFintype (F × F)).map powMap) a) +
        biasModP ((PMF.uniformOfFintype (F × F)).map powMap) a‖ := by rw [sub_add_cancel]
    _ ≤ ‖biasModP ((uniformBits s).map (powMap ∘ sample)) a -
          biasModP ((PMF.uniformOfFintype (F × F)).map powMap) a‖ +
        ‖biasModP ((PMF.uniformOfFintype (F × F)).map powMap) a‖ := norm_add_le _ _
    _ ≤ 2 * dist ((uniformBits s).map (powMap ∘ sample))
          ((PMF.uniformOfFintype (F × F)).map powMap) +
        (n : ℝ) / (p : ℝ) ^ r := add_le_add hshift (hpow_bias a ha)
    _ ≤ (n : ℝ) / (p : ℝ) ^ r + (p : ℝ) ^ (2 * r) / (2 : ℝ) ^ s := by linarith

/-! ### Directional derivative degree drop -/

/-- Evaluation of a shifted multivariate polynomial `aeval (X + C v) f` at `y` equals
`eval (y + v) f`. -/
theorem eval_aeval_shift {p n : ℕ} (f : MvPolynomial (Fin n) (ZMod p))
    (y v : Fin n → ZMod p) :
    MvPolynomial.eval y (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) f) =
      MvPolynomial.eval (y + v) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_add, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Pi.add_apply, hf]

/-- Support helper: every nonzero coefficient of `(X i + C a)^e` has monomial `Finsupp.single i k`
with `k ≤ e`. -/
private theorem coeff_X_add_C_pow_ne_zero {p n : ℕ} (i : Fin n) (a : ZMod p) (e : ℕ)
    (t : Fin n →₀ ℕ) (ht : ((MvPolynomial.X i + MvPolynomial.C a) ^ e).coeff t ≠ 0) :
    ∃ k ≤ e, t = Finsupp.single i k := by
  rw [add_pow, MvPolynomial.coeff_sum] at ht
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have hkle : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine ⟨k, hkle, ?_⟩
  have hterm : MvPolynomial.X i ^ k * MvPolynomial.C a ^ (e - k) * ((e.choose k : ℕ) :
      MvPolynomial (Fin n) (ZMod p)) =
      MvPolynomial.monomial (Finsupp.single i k) (a ^ (e - k) * (e.choose k : ZMod p)) := by
    rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.C_pow,
      ← MvPolynomial.C_eq_natCast, ← MvPolynomial.C_mul, mul_comm (MvPolynomial.monomial _ _),
      MvPolynomial.C_mul_monomial, mul_one]
  rw [hterm, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with heq
  · exact heq.symm
  · exact absurd rfl hne

/-- Leading coefficient of `(X i + C a)^e` at `Finsupp.single i e` is `1`. -/
private theorem coeff_X_add_C_pow_self {p n : ℕ} (i : Fin n) (a : ZMod p) (e : ℕ) :
    ((MvPolynomial.X i + MvPolynomial.C a) ^ e).coeff (Finsupp.single i e) = 1 := by
  rw [add_pow, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single e]
  · simp [MvPolynomial.X_pow_eq_monomial]
  · intro k hk hne
    have hterm : MvPolynomial.X i ^ k * MvPolynomial.C a ^ (e - k) * ((e.choose k : ℕ) :
        MvPolynomial (Fin n) (ZMod p)) =
        MvPolynomial.monomial (Finsupp.single i k) (a ^ (e - k) * (e.choose k : ZMod p)) := by
      rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.C_pow,
        ← MvPolynomial.C_eq_natCast, ← MvPolynomial.C_mul, mul_comm (MvPolynomial.monomial _ _),
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hterm, MvPolynomial.coeff_monomial]
    have hne_s : Finsupp.single i k ≠ Finsupp.single i e := fun h => by
      have := congrArg (fun f : Fin n →₀ ℕ => f i) h
      simp only [Finsupp.single_eq_same] at this; exact hne this
    simp [hne_s]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- Directional derivative of a multivariate polynomial `f : MvPolynomial (Fin n) (ZMod p)` by
shift `v : Fin n → ZMod p`: `Δ_v f(x) = f(x + v) - f(x)` has total degree strictly less than
`f.totalDegree` (hence `≤ d` when `f.totalDegree ≤ d + 1`). -/
theorem totalDegree_shift_sub_le {p n d : ℕ} (f : MvPolynomial (Fin n) (ZMod p))
    (hf : f.totalDegree ≤ d + 1) (v : Fin n → ZMod p) :
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) f - f).totalDegree ≤
      d := by
  -- Coordinate upper bound on nonzero coefficients of `∏ i ∈ T, (X i + C (v i))^{e i}`
  have hle_i : ∀ (T : Finset (Fin n)) (e : Fin n → ℕ) (t : Fin n →₀ ℕ),
      (∏ i ∈ T, (MvPolynomial.X i + MvPolynomial.C (v i)) ^ (e i)).coeff t ≠ 0 →
      ∀ j : Fin n, t j ≤ if j ∈ T then e j else 0 := by
    intro T e
    induction T using Finset.cons_induction with
    | empty =>
      intro t ht j
      rw [Finset.prod_empty, MvPolynomial.coeff_one] at ht
      split_ifs at ht with ht0
      · rw [← ht0]; simp
      · exact absurd rfl ht
    | cons i T hi ihT =>
      intro t ht j
      rw [Finset.prod_cons, MvPolynomial.coeff_mul] at ht
      obtain ⟨⟨t₁, t₂⟩, ht12, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      obtain ⟨k, hkle, rfl⟩ := coeff_X_add_C_pow_ne_zero i (v i) (e i) t₁ (left_ne_zero_of_mul htne)
      have ht2_le := ihT t₂ (right_ne_zero_of_mul htne) j
      have hsum_j := congrArg (fun f : Fin n →₀ ℕ => f j) (Finset.mem_antidiagonal.mp ht12)
      simp only [Finsupp.add_apply] at hsum_j
      by_cases hji : j = i
      · subst hji
        simp only [Finsupp.single_eq_same, Finset.mem_cons_self, ↓reduceIte] at hsum_j ⊢
        simp only [hi, ↓reduceIte] at ht2_le
        omega
      · have h0 : Finsupp.single i k j = 0 :=
          Finsupp.single_eq_of_ne (by rintro rfl; exact hji rfl)
        rw [h0, zero_add] at hsum_j
        simp only [Finset.mem_cons, hji, false_or]
        omega
  -- Leading coefficient of `∏ i ∈ T, (X i + C (v i))^{e i}` is `1`
  have hlead : ∀ (T : Finset (Fin n)) (e : Fin n → ℕ),
      (∏ i ∈ T, (MvPolynomial.X i + MvPolynomial.C (v i)) ^ (e i)).coeff
        (∑ i ∈ T, Finsupp.single i (e i)) = 1 := by
    intro T e
    induction T using Finset.cons_induction with
    | empty => simp
    | cons i T hi ih =>
      rw [Finset.prod_cons, Finset.sum_cons, MvPolynomial.coeff_mul]
      set a₀ : Fin n →₀ ℕ := Finsupp.single i (e i) with ha₀_def
      set b₀ : Fin n →₀ ℕ := ∑ j ∈ T, Finsupp.single j (e j) with hb₀_def
      rw [Finset.sum_eq_single (a₀, b₀)]
      · rw [coeff_X_add_C_pow_self, ih, mul_one]
      · rintro ⟨a, b⟩ hab hne
        have hadd : a + b = a₀ + b₀ := Finset.mem_antidiagonal.mp hab
        by_cases ha0 : ((MvPolynomial.X i + MvPolynomial.C (v i)) ^ (e i)).coeff a = 0
        · rw [ha0, zero_mul]
        · by_cases hb0 : (∏ j ∈ T, (MvPolynomial.X j + MvPolynomial.C (v j)) ^ (e j)).coeff b = 0
          · rw [hb0, mul_zero]
          · exfalso
            obtain ⟨k, _, rfl⟩ := coeff_X_add_C_pow_ne_zero i (v i) (e i) a ha0
            have hb_i : b i = 0 := Nat.eq_zero_of_le_zero (by simpa [hi] using hle_i T e b hb0 i)
            have hb0_i : b₀ i = 0 := by
              rw [hb₀_def]
              have hsum0 : ∀ (U : Finset (Fin n)), i ∉ U →
                  (∑ j ∈ U, Finsupp.single j (e j)) i = 0 := fun U => by
                induction U using Finset.cons_induction with
                | empty => intro _; simp
                | cons j T' hj ihT' =>
                  intro hiU
                  rw [Finset.sum_cons, Finsupp.add_apply]
                  have hji : j ≠ i := fun h => hiU (h ▸ Finset.mem_cons_self j T')
                  have hiT' : i ∉ T' := fun h => hiU (Finset.mem_cons_of_mem h)
                  rw [Finsupp.single_eq_of_ne hji.symm, ihT' hiT', add_zero]
              exact hsum0 T hi
            have hki : k = e i := by
              have h := congrArg (fun f : Fin n →₀ ℕ => f i) hadd
              simp only [Finsupp.add_apply, ha₀_def, Finsupp.single_eq_same, hb_i, hb0_i,
                add_zero] at h
              exact h
            have ha_eq : Finsupp.single i k = a₀ := by rw [hki, ha₀_def]
            have hb_eq : b = b₀ := by rw [ha_eq] at hadd; exact add_left_cancel hadd
            exact hne (Prod.ext ha_eq hb_eq)
      · intro h; rw [Finset.mem_antidiagonal] at h; exact absurd rfl h
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs_supp => ?_
  by_contra hgt
  have hs : d < s.sum fun _ e => e := by omega
  refine (MvPolynomial.mem_support_iff.mp hs_supp) ?_
  have hmon : ∀ (m : Fin n →₀ ℕ) (c : ZMod p), (m.sum fun _ e => e) ≤ d + 1 →
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i))
        (MvPolynomial.monomial m c) - MvPolynomial.monomial m c).coeff s = 0 := by
    intro m c hm
    have hcoeff_sub :
        (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (v i))
          (MvPolynomial.monomial m c) - MvPolynomial.monomial m c).coeff s =
        c * ((∏ i ∈ m.support, (MvPolynomial.X i + MvPolynomial.C (v i)) ^ (m i)).coeff s -
          if m = s then 1 else 0) := by
      rw [MvPolynomial.coeff_sub, MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial,
        MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul, Finsupp.prod]
      split_ifs <;> ring
    rw [hcoeff_sub]
    suffices hprod :
        (∏ i ∈ m.support, (MvPolynomial.X i + MvPolynomial.C (v i)) ^ (m i)).coeff s =
        if m = s then 1 else 0 by
      rw [hprod, sub_self, mul_zero]
    by_cases hms : m = s
    · subst hms
      simp only [↓reduceIte]
      have hm_eq : m = ∑ i ∈ m.support, Finsupp.single i (m i) :=
        (Finsupp.univ_sum_single m).symm.trans
          (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            simp [Finsupp.notMem_support_iff.mp hi]).symm
      conv_lhs => arg 2; rw [hm_eq]
      exact hlead m.support m
    · simp only [hms, ↓reduceIte]
      by_contra hne0
      have hsle : ∀ j : Fin n, s j ≤ m j := by
        intro j
        have h := hle_i m.support m s hne0 j
        by_cases hj : j ∈ m.support
        · simpa [hj] using h
        · have hm0 : m j = 0 := Finsupp.notMem_support_iff.mp hj
          simpa [hj, hm0] using h
      have hsum_eq : (s.sum fun _ e => e) = m.sum fun _ e => e := by
        have hle_sum : (s.sum fun _ e => e) ≤ m.sum fun _ e => e := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.sum_le_sum fun j _ => hsle j
        omega
      apply hms
      ext j
      by_contra hne_j
      have hlt_j : s j < m j := lt_of_le_of_ne (hsle j) (Ne.symm hne_j)
      have hlt_sum : (s.sum fun _ e => e) < m.sum fun _ e => e := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_lt_sum (fun i _ => hsle i) ⟨j, Finset.mem_univ j, hlt_j⟩
      omega
  have hf_eq : f = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) := f.as_sum
  conv_lhs => rw [hf_eq]
  rw [map_sum, ← Finset.sum_sub_distrib, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => hmon m (f.coeff m) ?_
  exact (MvPolynomial.le_totalDegree hm).trans hf

end Papers.arxiv_2506_01832
