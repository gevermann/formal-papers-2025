module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, "Hadamard's lemma in
   separable Hilbert spaces", arXiv:2502.11249, https://arxiv.org/abs/2502.11249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2502_11249.Hadamard

/-!
# Taylor Series Expansion via Hadamard's Lemma in Separable Hilbert Spaces

Formalization of Section 4.1 (`Taylor series expansion`, Theorem `th:Taylor-expansion`) of
Arian Bërdëllima, *Hadamard's lemma in separable Hilbert spaces* (`arXiv:2502.11249`).

## Main declarations

* `Papers.arxiv_2502_11249.iteratedCoordTSum` and
  `Papers.arxiv_2502_11249.IteratedCoordSummable`: recursive unconditional orthonormal-basis
  series sum and summability predicate for multi-indexed coordinate expansions.
* `Papers.arxiv_2502_11249.continuousMultilinearMap_iteratedCoordTSum`: every continuous
  $m$-multilinear functional $M$ on $H$ evaluated at $(y, \dots, y)$ equals the unconditionally
  convergent iterated series
  $\sum_{k_0} y_{k_0} \cdots \sum_{k_{m-1}} y_{k_{m-1}} M(u_{k_0}, \dots, u_{k_{m-1}})$.
* `Papers.arxiv_2502_11249.taylorRemainderMap`: the smooth $(n + 1)$-multilinear remainder
  operator $G(x) = \frac{1}{n!} \int_0^1 (1 - t)^n D^{n+1} f(a + t(x - a))\,dt$.
* `Papers.arxiv_2502_11249.taylor_expansion`: Theorem 2 (`th:Taylor-expansion`) of the source
  preprint, establishing both the coordinate-free multilinear Taylor expansion with smooth
  remainder $G(x)$ and its multi-indexed orthonormal-basis series expansion.

## Source correspondence

* Theorem 2 (`th:Taylor-expansion`, lines 245–291 of
  `Hadamard_Lemma.tex`).

## Formalization Notes

None in Section 4.1; see `README.md#formalization-notes` for Section 4.2.
-/

@[expose] public section

namespace Papers.arxiv_2502_11249

open Set Topology Filter MeasureTheory intervalIntegral
open scoped InnerProductSpace

section IteratedSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Iterated orthonormal-basis series
$\sum_{k_0} y_{k_0} \sum_{k_1} y_{k_1} \cdots \sum_{k_{m-1}} y_{k_{m-1}} c(k_0, \dots, k_{m-1})$. -/
noncomputable def iteratedCoordTSum (b : HilbertBasis ℕ ℝ H) (y : H) :
    {m : ℕ} → ((Fin m → ℕ) → ℝ) → ℝ
  | 0, c => c Fin.elim0
  | _ + 1, c => ∑' k : ℕ, coord b k y * iteratedCoordTSum b y (fun tail ↦ c (Fin.cons k tail))

@[simp]
theorem iteratedCoordTSum_zero (b : HilbertBasis ℕ ℝ H) (y : H) (c : (Fin 0 → ℕ) → ℝ) :
    iteratedCoordTSum b y c = c Fin.elim0 :=
  rfl

@[simp]
theorem iteratedCoordTSum_succ (b : HilbertBasis ℕ ℝ H) (y : H) {m : ℕ}
    (c : (Fin (m + 1) → ℕ) → ℝ) :
    iteratedCoordTSum b y c =
      ∑' k : ℕ, coord b k y * iteratedCoordTSum b y (fun tail ↦ c (Fin.cons k tail)) :=
  rfl

/-- Unconditional summability at every nested level of `iteratedCoordTSum`. -/
def IteratedCoordSummable (b : HilbertBasis ℕ ℝ H) (y : H) :
    {m : ℕ} → ((Fin m → ℕ) → ℝ) → Prop
  | 0, _ => True
  | _ + 1, c =>
      (∀ k : ℕ, IteratedCoordSummable b y (fun tail ↦ c (Fin.cons k tail))) ∧
      Summable (fun k : ℕ ↦ coord b k y * iteratedCoordTSum b y (fun tail ↦ c (Fin.cons k tail)))

/-- Every continuous `m`-multilinear functional `M` on `H` evaluated at `(y, ..., y)` expands
as an unconditionally convergent iterated coordinate series along `b : HilbertBasis ℕ ℝ H`. -/
theorem continuousMultilinearMap_iteratedCoordTSum {m : ℕ} (b : HilbertBasis ℕ ℝ H)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ H) ℝ) (y : H) :
    IteratedCoordSummable b y (fun idx ↦ M (fun r ↦ b (idx r))) ∧
      iteratedCoordTSum b y (fun idx ↦ M (fun r ↦ b (idx r))) = M (fun _ ↦ y) := by
  induction m with
  | zero =>
    refine ⟨trivial, ?_⟩
    simp only [iteratedCoordTSum]
    congr 1
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    have hfun : ∀ k : ℕ,
        (fun tail : Fin m → ℕ ↦ M (fun r ↦ b (Fin.cons (α := fun _ ↦ ℕ) k tail r))) =
        (fun tail : Fin m → ℕ ↦ M (Fin.cons (b k) (fun r ↦ b (tail r)))) := by
      intro k
      ext tail
      congr 1
      ext r
      refine Fin.cases ?_ ?_ r <;> simp
    have hstep : ∀ k : ℕ,
        IteratedCoordSummable b y (fun tail ↦ M (Fin.cons (b k) (fun r ↦ b (tail r)))) ∧
        iteratedCoordTSum b y (fun tail ↦ M (Fin.cons (b k) (fun r ↦ b (tail r)))) =
          M (Fin.cons (b k) (fun _ ↦ y)) := by
      intro k
      simpa only [ContinuousMultilinearMap.curryLeft_apply] using ih (M.curryLeft (b k))
    have hsum : HasSum (fun k : ℕ ↦ coord b k y * M (Fin.cons (b k) (fun _ ↦ y)))
        (M (fun _ ↦ y)) := by
      have hs := hasSum_continuousMultilinearMap_step b M y (fun _ ↦ y)
      have hcons : (Fin.cons y (fun _ : Fin m ↦ y)) = (fun _ : Fin (m + 1) ↦ y) := by
        ext r
        refine Fin.cases ?_ ?_ r <;> simp
      rwa [hcons] at hs
    refine ⟨⟨fun k ↦ ?_, ?_⟩, ?_⟩
    · rw [hfun k]
      exact (hstep k).1
    · have heq : (fun k : ℕ ↦ coord b k y *
          iteratedCoordTSum b y (fun tail ↦ M (fun r ↦ b (Fin.cons (α := fun _ ↦ ℕ) k tail r)))) =
          (fun k : ℕ ↦ coord b k y * M (Fin.cons (b k) (fun _ ↦ y))) := by
        ext k
        rw [hfun k, (hstep k).2]
      rw [heq]
      exact hsum.summable
    · simp only [iteratedCoordTSum]
      have heq : (fun k : ℕ ↦ coord b k y *
          iteratedCoordTSum b y (fun tail ↦ M (fun r ↦ b (Fin.cons (α := fun _ ↦ ℕ) k tail r)))) =
          (fun k : ℕ ↦ coord b k y * M (Fin.cons (b k) (fun _ ↦ y))) := by
        ext k
        rw [hfun k, (hstep k).2]
      rw [heq]
      exact hsum.tsum_eq

end IteratedSeries

section TaylorExpansion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The integral Taylor remainder operator of order `n`:
$G(x) = \frac{1}{n!} \int_0^1 (1 - t)^n D^{n+1} f(a + t(x - a))\,dt$. -/
noncomputable def taylorRemainderMap (f : H → ℝ) (n : ℕ) (a x : H) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ H) ℝ :=
  ((n.factorial : ℝ)⁻¹) •
    ∫ t in (0 : ℝ)..1, ((1 - t) ^ n) • iteratedFDeriv ℝ (n + 1) f (a + t • (x - a))

omit [CompleteSpace H] in
/-- Smoothness of `taylorRemainderMap f n a` on any open star-convex neighborhood `U` of `a`. -/
theorem contDiffOn_taylorRemainderMap {f : H → ℝ} {U : Set H} {a : H}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (taylorRemainderMap f n a) U := by
  intro x₀ hx₀
  obtain ⟨V, hV, hx₀V, _, hVtube⟩ := exists_isOpen_nhds_starConvex_tube hU hstar hx₀
  have hderiv : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ (n + 1) f) U :=
    contDiffOn_iteratedFDeriv_of_contDiffOn hU hf (n + 1)
  have hline : ContDiff ℝ (⊤ : ℕ∞) (fun p : H × ℝ ↦ a + p.2 • (p.1 - a)) :=
    contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun (x : H) (t : ℝ) ↦
        ((1 - t) ^ n) • iteratedFDeriv ℝ (n + 1) f (a + t • (x - a)))
      (V ×ˢ uIcc (0 : ℝ) 1) := by
    have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun p : H × ℝ ↦ (1 - p.2) ^ n) :=
      (contDiff_const.sub contDiff_snd).pow n
    refine hpoly.contDiffOn.smul (hderiv.comp hline.contDiffOn fun p hp ↦ ?_)
    rw [uIcc_of_le zero_le_one] at hp
    exact hVtube p.1 hp.1 p.2 hp.2
  have hparam : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x ↦ ∫ t in (0 : ℝ)..1, ((1 - t) ^ n) • iteratedFDeriv ℝ (n + 1) f (a + t • (x - a))) V :=
    hcomp.parametric_intervalIntegral hV
  have hsmul : ContDiffOn ℝ (⊤ : ℕ∞) (taylorRemainderMap f n a) V :=
    show ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x ↦ ((n.factorial : ℝ)⁻¹) •
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ n) • iteratedFDeriv ℝ (n + 1) f (a + t • (x - a))) V from
      (contDiffOn_const (c := ((n.factorial : ℝ)⁻¹))).smul hparam
  exact (hsmul.contDiffAt (hV.mem_nhds hx₀V)).contDiffWithinAt

omit [CompleteSpace H] in
/-- Each multi-indexed coordinate function $g_i(x) = G(x)(b_{i_0}, \dots, b_{i_n})$ of
`taylorRemainderMap f n a` is $C^\infty$ on `U`. -/
theorem contDiffOn_taylorRemainderCoord {f : H → ℝ} {U : Set H} {a : H}
    (b : HilbertBasis ℕ ℝ H) (hU : IsOpen U) (hstar : StarConvex ℝ a U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (n : ℕ) (idx : Fin (n + 1) → ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ taylorRemainderMap f n a x (fun r ↦ b (idx r))) U := by
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ H) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ H) ℝ (fun r ↦ b (idx r))
  exact ev.contDiff.comp_contDiffOn (contDiffOn_taylorRemainderMap hU hstar hf n)

omit [CompleteSpace H] in
private lemma continuousOn_iteratedFDeriv_line {f : H → ℝ} {U : Set H} {a x : H}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hx : x ∈ U) (m : ℕ) :
    ContinuousOn (fun t : ℝ ↦ iteratedFDeriv ℝ m f (a + t • (x - a))) (uIcc (0 : ℝ) 1) := by
  have hd : ContinuousOn (iteratedFDeriv ℝ m f) U :=
    (contDiffOn_iteratedFDeriv_of_contDiffOn hU hf m).continuousOn
  have hline : Continuous (fun t : ℝ ↦ a + t • (x - a)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine hd.comp hline.continuousOn fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact starConvex_line_mem hstar hx ht.1 ht.2

omit [CompleteSpace H] in
private lemma taylorRemainderMap_apply_eq_integral {f : H → ℝ} {U : Set H} {a x : H}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hx : x ∈ U) (n : ℕ) (v : Fin (n + 1) → H) :
    taylorRemainderMap f n a x v = ((n.factorial : ℝ)⁻¹) *
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ n) * iteratedFDeriv ℝ (n + 1) f (a + t • (x - a)) v := by
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - t) ^ n) • iteratedFDeriv ℝ (n + 1) f (a + t • (x - a)))
      volume (0 : ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((continuous_const.sub continuous_id).pow n).continuousOn.smul
      (continuousOn_iteratedFDeriv_line hU hstar hf hx (n + 1))
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ H) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) ↦ H) ℝ v
  have hcomm := ev.intervalIntegral_comp_comm hint
  simp only [taylorRemainderMap, smul_apply, smul_eq_mul]
  congr 1
  simpa only [ev, ContinuousMultilinearMap.apply_apply, smul_apply, smul_eq_mul] using hcomm.symm

omit [CompleteSpace H] in
private lemma taylorRemainder_step {f : H → ℝ} {U : Set H} {a x : H}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hx : x ∈ U) (n : ℕ) :
    taylorRemainderMap f n a x (fun _ ↦ x - a) =
      (((n + 1).factorial : ℝ)⁻¹) * iteratedFDeriv ℝ (n + 1) f a (fun _ ↦ x - a) +
        taylorRemainderMap f (n + 1) a x (fun _ ↦ x - a) := by
  rw [taylorRemainderMap_apply_eq_integral hU hstar hf hx n,
    taylorRemainderMap_apply_eq_integral hU hstar hf hx (n + 1)]
  let u : ℝ → ℝ := fun t ↦ -(((1 - t) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ))
  let u' : ℝ → ℝ := fun t ↦ (1 - t) ^ n
  let v : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ (n + 1) f (a + t • (x - a)) (fun _ ↦ x - a)
  let v' : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ (n + 2) f (a + t • (x - a)) (fun _ ↦ x - a)
  have hu_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (n + 1))
        ((n + 1 : ℕ) * (1 - t) ^ n * (-1)) t := by
      convert h1.pow (n + 1) using 1
      simp only [Nat.add_sub_cancel]
    have h3 : HasDerivAt u (-(((n + 1 : ℕ) * (1 - t) ^ n * (-1)) / ((n + 1 : ℕ) : ℝ))) t :=
      (h2.div_const ((n + 1 : ℕ) : ℝ)).neg
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    convert h3 using 1
    dsimp only [u']
    field_simp [hne]
  have hv_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hd := hasDerivAt_iteratedFDeriv_apply_line hU hf (n + 1) a (x - a) (fun _ ↦ x - a)
      (starConvex_line_mem hstar hx ht.1 ht.2)
    have hcons : (Fin.cons (x - a) (fun _ : Fin (n + 1) ↦ x - a)) =
        (fun _ : Fin (n + 2) ↦ x - a) := by
      ext r
      refine Fin.cases ?_ ?_ r <;> simp
    simpa only [v, v', hcons] using hd
  have hu'_int : IntervalIntegrable u' volume (0 : ℝ) 1 :=
    (((continuous_const.sub continuous_id).pow n).continuousOn).intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume (0 : ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) ↦ H) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 2) ↦ H) ℝ (fun _ ↦ x - a)
    exact ev.continuous.comp_continuousOn
      (continuousOn_iteratedFDeriv_line hU hstar hf hx (n + 2))
  have hibp := integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
  have h1 : (∫ t in (0 : ℝ)..1, ((1 - t) ^ n) *
      iteratedFDeriv ℝ (n + 1) f (a + t • (x - a)) (fun _ ↦ x - a)) =
      (((n + 1 : ℕ) : ℝ)⁻¹) * iteratedFDeriv ℝ (n + 1) f a (fun _ ↦ x - a) +
      (((n + 1 : ℕ) : ℝ)⁻¹) * ∫ t in (0 : ℝ)..1, ((1 - t) ^ (n + 1)) *
        iteratedFDeriv ℝ (n + 2) f (a + t • (x - a)) (fun _ ↦ x - a) := by
    have hmul_neg : (∫ t in (0 : ℝ)..1, u t * v' t) =
        -(((n + 1 : ℕ) : ℝ)⁻¹) * ∫ t in (0 : ℝ)..1, ((1 - t) ^ (n + 1)) *
          iteratedFDeriv ℝ (n + 2) f (a + t • (x - a)) (fun _ ↦ x - a) := by
      have hrew : (fun t : ℝ ↦ u t * v' t) =
          (fun t : ℝ ↦ (-(((n + 1 : ℕ) : ℝ)⁻¹)) * (((1 - t) ^ (n + 1)) *
            iteratedFDeriv ℝ (n + 2) f (a + t • (x - a)) (fun _ ↦ x - a))) := by
        ext t
        simp only [u, v', div_eq_mul_inv]
        ring
      rw [hrew, intervalIntegral.integral_const_mul]
    have hibp' : (∫ t in (0 : ℝ)..1, u' t * v t) = u 1 * v 1 - u 0 * v 0 -
        ∫ t in (0 : ℝ)..1, u t * v' t := by
      linarith [hibp]
    simp only [u, v, sub_self, zero_pow (Nat.succ_ne_zero n), zero_div, neg_zero, zero_mul,
      sub_zero, one_pow, zero_smul, add_zero, zero_sub] at hibp'
    rw [hmul_neg, one_div] at hibp'
    change ∫ t in (0 : ℝ)..1, u' t * v t = _
    linarith [hibp']
  rw [h1]
  have hfact :
      (((n + 1).factorial : ℝ)⁻¹) = ((n.factorial : ℝ)⁻¹) * (((n + 1 : ℕ) : ℝ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
  rw [hfact]
  ring

omit [CompleteSpace H] in
/-- Coordinate-free Taylor expansion of order `n` on an open star-convex neighborhood `U` of `a`:
$f(x) = f(a) + \sum_{m=1}^n \frac{1}{m!} D^m f(a)(x - a, \dots, x - a) +
G(x)(x - a, \dots, x - a)$. -/
theorem taylor_expansion_coordinate_free {f : H → ℝ} {U : Set H} {a x : H}
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hx : x ∈ U) (n : ℕ) :
    f x = f a +
      (∑ m ∈ Finset.Icc 1 n, (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m f a (fun _ ↦ x - a)) +
      taylorRemainderMap f n a x (fun _ ↦ x - a) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero]
    rw [taylorRemainderMap_apply_eq_integral hU hstar hf hx 0]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (a + s • (x - a)))
          (iteratedFDeriv ℝ 1 f (a + t • (x - a)) (fun _ ↦ x - a)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hd := hasDerivAt_iteratedFDeriv_apply_line hU hf 0 a (x - a) Fin.elim0
        (starConvex_line_mem hstar hx ht.1 ht.2)
      have hcons : (Fin.cons (x - a) Fin.elim0) = (fun _ : Fin 1 ↦ x - a) := by
        ext r
        fin_cases r
        rfl
      simpa only [iteratedFDeriv_zero_apply, zero_add, hcons] using hd
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ iteratedFDeriv ℝ 1 f (a + t • (x - a)) (fun _ ↦ x - a))
        volume (0 : ℝ) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ H) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ H) ℝ (fun _ ↦ x - a)
      exact ev.continuous.comp_continuousOn
        (continuousOn_iteratedFDeriv_line hU hstar hf hx 1)
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_smul, add_sub_cancel, zero_smul, add_zero] at hftc
    linarith
  | succ n ih =>
    have hicc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [ih, hicc, Finset.sum_insert (by simp), taylorRemainder_step hU hstar hf hx n]
    ring

omit [CompleteSpace H] in
/-- **Theorem 2 (`th:Taylor-expansion`)**: Taylor series expansion with remainder of order `n`
for a $C^\infty$ function $f : H \to \mathbb{R}$ on an open star-convex neighborhood $U$ of
$a \in H$, yielding both the smooth $(n+1)$-multilinear remainder operator $G$ and the
multi-indexed smooth coordinate functions $g_i$ along an orthonormal basis
`b : HilbertBasis ℕ ℝ H`. -/
theorem taylor_expansion {f : H → ℝ} {U : Set H} {a : H} (b : HilbertBasis ℕ ℝ H)
    (hU : IsOpen U) (hstar : StarConvex ℝ a U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (n : ℕ) :
    ∃ (G : H → ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ H) ℝ)
      (g : (Fin (n + 1) → ℕ) → H → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
      (∀ idx : Fin (n + 1) → ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (g idx) U) ∧
      ∀ x ∈ U,
        f x = f a +
          (∑ m ∈ Finset.Icc 1 n, (m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m f a (fun _ ↦ x - a)) +
          G x (fun _ ↦ x - a) ∧
        IteratedCoordSummable b (x - a) (fun idx ↦ g idx x) ∧
        G x (fun _ ↦ x - a) = iteratedCoordTSum b (x - a) (fun idx ↦ g idx x) := by
  refine ⟨taylorRemainderMap f n a,
    fun idx x ↦ taylorRemainderMap f n a x (fun r ↦ b (idx r)),
    contDiffOn_taylorRemainderMap hU hstar hf n,
    fun idx ↦ contDiffOn_taylorRemainderCoord b hU hstar hf n idx,
    fun x hx ↦ ?_⟩
  obtain ⟨hsumm, htsum⟩ :=
    continuousMultilinearMap_iteratedCoordTSum b (taylorRemainderMap f n a x) (x - a)
  exact ⟨taylor_expansion_coordinate_free hU hstar hf hx n, hsumm, htsum.symm⟩

end TaylorExpansion

end Papers.arxiv_2502_11249
