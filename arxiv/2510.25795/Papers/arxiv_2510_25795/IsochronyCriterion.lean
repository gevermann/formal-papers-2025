module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Vera, "Trivial Isochronous Centers in
   Odd Degrees: a Two--Branch Picture", arXiv:2510.25795 (v1), https://arxiv.org/abs/2510.25795v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25795.Defs
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Classical Isochrony Criterion, Even-Degree Obstruction, and Structural Tools

Formalizes Section 1 (`eq:iso-criterion`, Lemma 1, Lemma 2) and Section 5 (`Even degrees and
nontrivial examples`) of `arXiv:2510.25795v1` on canonical carriers from
`PaperLib.Dynamics.PlanarCenter.TrivialIsochronous` and `Papers.arxiv_2510_25795.Defs`:

1. **Symplectic conjugacy & isochronicity (`eq:iso-criterion`, §1)**: Jacobian pushforward
   `Df(p) · X_H(p) = (det Df)(p) · (-f₂(p), f₁(p))`, local/global `2π`-isochronous centers at
   `(0, 0)`, harmonic rotation along integral curves, and globality from injectivity/inverses.
2. **Degree relations & even-degree obstruction (§1, §5)**: `deg H = 2 max(deg f₁, deg f₂)`,
   odd system degree `2 max(deg f₁, deg f₂) - 1`, and nonexistence in even system degrees.
3. **Tools of Braun–Llibre–Mereu (§1, Lemmas 1–2)**: Homogeneous Jacobian degeneracy (divisibility
   and general `gcd(m, n)` forms) and linear-shear conjugation of `∂_x + β ∂_y` to `∂_x` with
   explicit `x`-integration (`polyAntiderivX`).
4. **Non-vacuity witnesses**: `harmonicHamiltonian` and the cubic `polyX ^ 3 + polyY ^ 3`.

## Source correspondence

- `trivial_isochronous_centers_note.tex`: Section 1 (lines 67–103)
  and Section 5 (lines 214–220), `arXiv:2510.25795v1`.
-/

public section

namespace Papers.arxiv_2510_25795

open MvPolynomial Dynamics

/-! ### 1. Symplectic Conjugacy and Genuine Isochronous Centers -/

/-- When `H = (1 / 2) * (f₁ ^ 2 + f₂ ^ 2)`, the Fréchet derivative of `(f₁, f₂)` pushes the
planar Hamiltonian vector field `X_H` forward to `(det Df) • (-f₂,
  f₁)`. -/
theorem jacobian_hamiltonianVectorField_eq {H f₁ f₂ : MvPolynomial (Fin 2) ℝ}
    (hH : H = C (1 / 2 : ℝ) * (f₁ ^ 2 + f₂ ^ 2)) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ (evalPlanar f₁ q, evalPlanar f₂ q)) p
        (planarHamiltonianFieldEval H p) =
      evalPlanar ((jacobianMatrix ![f₁, f₂]).det) p • (-evalPlanar f₂ p, evalPlanar f₁ p) :=
  Dynamics.jacobian_planarHamiltonianFieldEval_eq hH p

/-- Any trivial isochronous polynomial triple `(H, f₁, f₂)` generates a genuine planar isochronous
center of `planarHamiltonianFieldEval H` at `(0, 0)` of period `2π`. -/
theorem isPlanarIsochronousCenter_of_trivialPoly {H f₁ f₂ : MvPolynomial (Fin 2) ℝ}
    (hiso : IsTrivialIsochronousCenterPoly H f₁ f₂) :
    IsPlanarIsochronousCenter (planarHamiltonianFieldEval H) Set.univ (0, 0) (2 * Real.pi) :=
  hiso.isPlanarIsochronousCenter

/-- Any trivial isochronous polynomial Hamiltonian `H` generates a genuine planar isochronous
center at `(0, 0)` of period `2π`. -/
theorem isPlanarIsochronousCenter_of_trivial {H : MvPolynomial (Fin 2) ℝ}
    (hiso : IsTrivialIsochronousCenter H) :
    IsPlanarIsochronousCenter (planarHamiltonianFieldEval H) Set.univ (0, 0) (2 * Real.pi) :=
  hiso.isPlanarIsochronousCenter

/-- Along any global integral curve `γ` of `planarHamiltonianFieldEval H` starting at `q`, the
image `(f₁(γ t), f₂(γ t))` rotates uniformly with period `2π`. -/
theorem periodic_harmonic_image_of_integral_curve {H f₁ f₂ : MvPolynomial (Fin 2) ℝ}
    (hiso : IsTrivialIsochronousCenterPoly H f₁ f₂) {q : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsPlanarIntegralCurveIn (planarHamiltonianFieldEval H) Set.univ q γ) :
    (∀ t : ℝ,
      evalPlanar f₁ (γ t) =
        evalPlanar f₁ q * Real.cos t - evalPlanar f₂ q * Real.sin t ∧
      evalPlanar f₂ (γ t) =
        evalPlanar f₁ q * Real.sin t + evalPlanar f₂ q * Real.cos t) ∧
    Function.Periodic
      (fun t ↦ (evalPlanar f₁ (γ t), evalPlanar f₂ (γ t))) (2 * Real.pi) :=
  hiso.periodic_image_of_integral_curve hγ

/-- If `(f₁, f₂)` is globally injective on `ℝ × ℝ`, every global integral curve `γ` of
`planarHamiltonianFieldEval H` is `2π`-periodic. -/
theorem global_isochronous_orbit_of_injective {H f₁ f₂ : MvPolynomial (Fin 2) ℝ}
    (hiso : IsTrivialIsochronousCenterPoly H f₁ f₂)
    (hinj : Function.Injective (fun p : ℝ × ℝ ↦ (evalPlanar f₁ p, evalPlanar f₂ p)))
    {q : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : IsPlanarIntegralCurveIn (planarHamiltonianFieldEval H) Set.univ q γ) :
    Function.Periodic γ (2 * Real.pi) :=
  hiso.periodic_integral_curve_of_injective hinj hγ

/-- If `(H, f₁, f₂)` satisfies the trivial isochrony criterion and `(f₁, f₂)` admits a polynomial
inverse `(g₁, g₂)`, then `H` generates both a global planar isochronous center of period `2π` and
a global trivial isochronous center. -/
theorem isGlobalPlanarIsochronousCenter_of_isPolyInverse
    {H f₁ f₂ g₁ g₂ : MvPolynomial (Fin 2) ℝ}
    (hiso : IsTrivialIsochronousCenterPoly H f₁ f₂)
    (hinv : IsPolyInverse ![f₁, f₂] ![g₁, g₂]) :
    IsGlobalPlanarIsochronousCenter (planarHamiltonianFieldEval H) (0, 0) (2 * Real.pi) ∧
      IsGlobalTrivialIsochronousCenter H := by
  refine ⟨hiso.isGlobalPlanarIsochronousCenter_of_isPolyInverse hinv,
    isGlobalTrivialIsochronousCenter_iff.mpr ⟨f₁, f₂, hiso, Function.LeftInverse.injective
      (g := fun w : ℝ × ℝ ↦ (evalPlanar g₁ w, evalPlanar g₂ w)) fun p ↦ by
        obtain ⟨hinv1, _⟩ := (isPolyInverse_def _ _).mp hinv
        have harg : (fun i : Fin 2 ↦ eval ![p.1, p.2] (![f₁, f₂] i)) =
            ![evalPlanar f₁ p, evalPlanar f₂ p] := by ext i; fin_cases i <;> rfl
        have h0 := congrArg (eval ![p.1, p.2]) (congrFun hinv1 0)
        have h1 := congrArg (eval ![p.1, p.2]) (congrFun hinv1 1)
        rw [eval_compPoly, eval_X, harg] at h0 h1
        ext <;> simpa [evalPlanar_def] using ‹_›⟩⟩

/-! ### 2. Degree Relations and Even-Degree Obstruction -/

/-- For any trivial isochronous center triple `(H, f₁, f₂)`, `1 ≤ max (deg f₁) (deg f₂)`,
`deg H = 2 * max (deg f₁) (deg f₂)`, and `systemDegree H = 2 * max (deg f₁) (deg f₂) - 1`. -/
theorem totalDegree_and_systemDegree_of_trivialPoly {H f₁ f₂ : MvPolynomial (Fin 2) ℝ}
    (hiso : IsTrivialIsochronousCenterPoly H f₁ f₂) :
    1 ≤ max f₁.totalDegree f₂.totalDegree ∧
      H.totalDegree = 2 * max f₁.totalDegree f₂.totalDegree ∧
      planarHamiltonianSystemDegree H = 2 * max f₁.totalDegree f₂.totalDegree - 1 :=
  Dynamics.totalDegree_and_systemDegree_of_isTrivialIsochronousCenterPoly hiso

/-- Every trivial polynomial isochronous center has odd system degree. -/
theorem odd_systemDegree_of_isTrivialIsochronousCenter {H : MvPolynomial (Fin 2) ℝ}
    (hiso : IsTrivialIsochronousCenter H) :
    Odd (planarHamiltonianSystemDegree H) :=
  Dynamics.odd_planarHamiltonianSystemDegree_of_isTrivialIsochronousCenter hiso

/-- No planar polynomial Hamiltonian system of even system degree admits a trivial polynomial
isochronous center (Section 5). -/
theorem even_systemDegree_not_isTrivialIsochronousCenter {H : MvPolynomial (Fin 2) ℝ}
    (heven : Even (planarHamiltonianSystemDegree H)) :
    ¬ IsTrivialIsochronousCenter H :=
  Dynamics.even_planarHamiltonianSystemDegree_not_isTrivialIsochronousCenter heven

/-- Remainder-zero (`% 2 = 0`) formulation of the even-degree obstruction. -/
theorem mod_two_eq_zero_not_isTrivialIsochronousCenter {H : MvPolynomial (Fin 2) ℝ}
    (heven : planarHamiltonianSystemDegree H % 2 = 0) :
    ¬ IsTrivialIsochronousCenter H :=
  even_systemDegree_not_isTrivialIsochronousCenter (Nat.even_iff.mpr heven)

/-! ### 3. Two Tools of Braun–Llibre–Mereu (Lemmas 1 and 2) -/

/-- Homogeneous Jacobian degeneracy (Lemma 1 of Braun–Llibre–Mereu, divisibility form): if `p, q`
are homogeneous of degrees `k * n` and `n` (`n, k ≥ 1`, `q ≠ 0`) with `det D(p, q) = 0`, then
`p = c * q ^ k` for some `c ∈ ℝ`. -/
theorem homogeneous_jacobian_degeneracy {p q : MvPolynomial (Fin 2) ℝ} {n k : ℕ}
    (hp : p.IsHomogeneous (k * n)) (hq : q.IsHomogeneous n) (hq0 : q ≠ 0)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hJ : (jacobianMatrix ![p, q]).det = 0) :
    ∃ c : ℝ, p = C c * q ^ k :=
  MvPolynomial.homogeneous_planarJacobian_degeneracy hp hq hq0 hn hk hJ

private lemma jacobian_pow_left (p q : MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    (jacobianMatrix ![p ^ n, q]).det = C (n : ℝ) * p ^ (n - 1) * (jacobianMatrix ![p, q]).det := by
  simp only [Matrix.det_fin_two, jacobianMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Derivation.leibniz_pow, nsmul_eq_mul, ← map_natCast C n]
  ring

private noncomputable def homogPoly (d : ℕ) (R : Polynomial ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ Finset.range (d + 1), C (R.coeff j) * X 0 ^ (d - j) * X 1 ^ j

private lemma homogPoly_isHomogeneous (d : ℕ) (R : Polynomial ℝ) :
    (homogPoly d R).IsHomogeneous d := by
  refine Finset.sum_induction _ (fun g : MvPolynomial (Fin 2) ℝ ↦ g.IsHomogeneous d)
    (fun _ _ ha hb ↦ ha.add hb) (isHomogeneous_zero _ _ _) fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h0 : (C (R.coeff j) * X 0 ^ (d - j) : MvPolynomial (Fin 2) ℝ).IsHomogeneous (d - j) := by
    simpa using (isHomogeneous_C (Fin 2) (R.coeff j)).mul ((isHomogeneous_X ℝ (0 : Fin 2)).pow _)
  simpa [Nat.sub_add_cancel hjd] using h0.mul ((isHomogeneous_X ℝ (1 : Fin 2)).pow j)

private lemma dehomog_C (c : ℝ) : PlaneAutomorphism.dehomog (C c) = Polynomial.C c := by
  rw [C_eq_algebraMap, AlgHom.commutes, ← Polynomial.C_eq_algebraMap]

private lemma dehomog_X_zero :
    PlaneAutomorphism.dehomog (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) = 1 := by
  ext j
  rw [PlaneAutomorphism.coeff_dehomog_of_isHomogeneous (isHomogeneous_X ℝ 0) j]
  have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  rcases j with _ | _ | j <;> simp [coeff_X, Polynomial.coeff_one, hne]

private lemma dehomog_X_one :
    PlaneAutomorphism.dehomog (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) = Polynomial.X := by
  ext j
  rw [PlaneAutomorphism.coeff_dehomog_of_isHomogeneous (isHomogeneous_X ℝ 1) j]
  have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
    have := DFunLike.congr_fun h 0; simp at this
  rcases j with _ | _ | j <;> simp [coeff_X, Polynomial.coeff_X, hne]

private lemma dehomog_homogPoly {d : ℕ} {R : Polynomial ℝ} (hdeg : R.natDegree ≤ d) :
    PlaneAutomorphism.dehomog (homogPoly d R) = R := by
  simp only [homogPoly, map_sum, map_mul, map_pow, dehomog_C, dehomog_X_zero, dehomog_X_one,
    one_pow, mul_one]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow R]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun j _ hj ↦ ?_).symm
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hj),
    map_zero, zero_mul]

private lemma exists_pow_eq_of_coprime_monic {P Q : Polynomial ℝ} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) (hQ0 : Q ≠ 0) (heq : P ^ b = Q ^ a) :
    ∃ R : Polynomial ℝ, R ^ a = P ∧ R ^ b = Q := by
  rcases Nat.eq_or_lt_of_le ha with rfl | _
  · exact ⟨P, pow_one P, heq.trans (pow_one Q)⟩
  · rcases Nat.eq_or_lt_of_le hb with rfl | hb1
    · exact ⟨Q, ((pow_one P).symm.trans heq).symm, pow_one Q⟩
    · obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hb1
      set v : ℕ := (a * u) / b
      have huv : a * u = b * v + 1 := (Nat.div_add_mod (a * u) b).symm.trans (by rw [hu])
      let K := FractionRing (Polynomial ℝ)
      let f := algebraMap (Polynomial ℝ) K
      have hQ_ne : f Q ≠ 0 := by
        simpa only [map_zero] using (FaithfulSMul.algebraMap_injective (Polynomial ℝ) K).ne hQ0
      let x : K := f P ^ u / f Q ^ v
      have hPQ_K : f P ^ b = f Q ^ a := by simpa only [map_pow] using congr_arg f heq
      have hxm : x ^ a = f P := by
        rw [show x = f P ^ u / f Q ^ v from rfl, div_pow, ← pow_mul, ← pow_mul, mul_comm u a,
          huv, pow_succ, pow_mul, pow_mul, hPQ_K, ← pow_mul, mul_comm a v, pow_mul]
        field_simp [pow_ne_zero _ (pow_ne_zero _ hQ_ne)]
      obtain ⟨R, hR⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
        (show 0 < a by omega) (hxm ▸ isIntegral_algebraMap)
      refine ⟨R, FaithfulSMul.algebraMap_injective (Polynomial ℝ) K (by rw [map_pow, hR, hxm]), ?_⟩
      have hxn : x ^ b = f Q := by
        rw [show x = f P ^ u / f Q ^ v from rfl, div_pow, ← pow_mul, ← pow_mul, mul_comm u b,
          pow_mul, hPQ_K, ← pow_mul, huv, mul_comm v b, pow_succ]
        field_simp [pow_ne_zero _ hQ_ne]
      exact FaithfulSMul.algebraMap_injective (Polynomial ℝ) K (by rw [map_pow, hR, hxn])

/-- Homogeneous Jacobian degeneracy (Lemma 1 of Braun–Llibre–Mereu, general `m, n ≥ 1` gcd form):
if `p, q ≠ 0` are homogeneous of degrees `m, n ≥ 1` with `det D(p, q) = 0`, then setting
`d = gcd m n`, there exist a nonzero homogeneous polynomial `r` of degree `d` and scalars
`c_p, c_q ∈ ℝ` such that `p = c_p * r ^ (m / d)` and `q = c_q * r ^ (n / d)`. -/
theorem homogeneous_jacobian_degeneracy_gcd {p q : MvPolynomial (Fin 2) ℝ} {m n : ℕ}
    (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hJ : (jacobianMatrix ![p, q]).det = 0) :
    let d := Nat.gcd m n
    ∃ (r : MvPolynomial (Fin 2) ℝ) (cp cq : ℝ),
      r.IsHomogeneous d ∧ r ≠ 0 ∧ p = C cp * r ^ (m / d) ∧ q = C cq * r ^ (n / d) := by
  intro d
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left n (by omega)
  set m' := m / d; set n' := n / d
  have hm_eq : m = m' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left m n)).symm
  have hn_eq : n = n' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right m n)).symm
  have hm' : 1 ≤ m' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hm_eq; omega
  have hn' : 1 ≤ n' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hn_eq; omega
  obtain ⟨c, hc⟩ := homogeneous_jacobian_degeneracy
    (by rw [show m' * n = n' * m by rw [hm_eq, hn_eq]; ring, mul_comm n' m]; exact hp.pow n')
    hq hq0 hn hm' (by rw [jacobian_pow_left, hJ, mul_zero])
  set P := PlaneAutomorphism.dehomog p; set Q := PlaneAutomorphism.dehomog q
  have hP0 : P ≠ 0 := fun h0 ↦ hp0 (PlaneAutomorphism.dehomog_injective_on_isHomogeneous hp
    (isHomogeneous_zero (Fin 2) ℝ m) (by simpa [P] using h0))
  have hQ0 : Q ≠ 0 := fun h0 ↦ hq0 (PlaneAutomorphism.dehomog_injective_on_isHomogeneous hq
    (isHomogeneous_zero (Fin 2) ℝ n) (by simpa [Q] using h0))
  have hdehom : P ^ n' = Polynomial.C c * Q ^ m' := by
    simpa only [map_mul, map_pow, dehomog_C] using congr_arg PlaneAutomorphism.dehomog hc
  set a := P.leadingCoeff; set b := Q.leadingCoeff
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hb0 : b ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hlc : a ^ n' = c * b ^ m' := by
    have h := congr_arg Polynomial.leadingCoeff hdehom
    rwa [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_pow] at h
  set P₀ := Polynomial.C a⁻¹ * P; set Q₀ := Polynomial.C b⁻¹ * Q
  have hP₀0 : P₀ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero ha0)) hP0
  have hQ₀0 : Q₀ ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hb0)) hQ0
  have hPQ₀ : P₀ ^ n' = Q₀ ^ m' := by
    simp only [P₀, Q₀, mul_pow, ← Polynomial.C_pow, hdehom, ← mul_assoc, ← Polynomial.C_mul]
    have hcoeff : a⁻¹ ^ n' * c = b⁻¹ ^ m' := by
      calc a⁻¹ ^ n' * c
          = a⁻¹ ^ n' * (c * (b ^ m' * b⁻¹ ^ m')) := by
            rw [← mul_pow, mul_inv_cancel₀ hb0, one_pow, mul_one]
        _ = (a⁻¹ ^ n' * a ^ n') * b⁻¹ ^ m' := by rw [← mul_assoc c, ← hlc, mul_assoc]
        _ = b⁻¹ ^ m' := by rw [← mul_pow, inv_mul_cancel₀ ha0, one_pow, one_mul]
    rw [hcoeff]
  obtain ⟨R, hRm, hRn⟩ := exists_pow_eq_of_coprime_monic hm' hn'
    (Nat.coprime_div_gcd_div_gcd hd_pos) hQ₀0 hPQ₀
  have hP₀_deg : P₀.natDegree ≤ m := le_trans (Polynomial.natDegree_C_mul_le a⁻¹ P)
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      rw [PlaneAutomorphism.coeff_dehomog_of_isHomogeneous hp,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj)])
  have hR0 : R ≠ 0 := fun h0 ↦ hP₀0 (by rw [← hRm, h0, zero_pow (by omega)])
  have hR_deg : R.natDegree ≤ d := by
    have hdeg_pow : (R ^ m').natDegree = m' * R.natDegree := Polynomial.natDegree_pow' (by
      rw [← Polynomial.leadingCoeff_pow, hRm]; exact Polynomial.leadingCoeff_ne_zero.mpr hP₀0)
    rw [hRm] at hdeg_pow; nlinarith [hm_eq]
  set r := homogPoly d R
  have hr_hom : r.IsHomogeneous d := homogPoly_isHomogeneous d R
  have hr_dehom : PlaneAutomorphism.dehomog r = R := dehomog_homogPoly hR_deg
  refine ⟨r, a, b, hr_hom, fun h0 ↦ hR0 (by rw [← hr_dehom, h0, map_zero]), ?_, ?_⟩
  · refine PlaneAutomorphism.dehomog_injective_on_isHomogeneous hp ?_ ?_
    · rw [hm_eq, mul_comm m' d]; simpa using (isHomogeneous_C (Fin 2) a).mul (hr_hom.pow m')
    · rw [map_mul, map_pow, dehomog_C, hr_dehom, hRm]
      simp [P₀, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha0]; rfl
  · refine PlaneAutomorphism.dehomog_injective_on_isHomogeneous hq ?_ ?_
    · rw [hn_eq, mul_comm n' d]; simpa using (isHomogeneous_C (Fin 2) b).mul (hr_hom.pow n')
    · rw [map_mul, map_pow, dehomog_C, hr_dehom, hRn]
      simp [Q₀, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hb0]; rfl

/-- Formal polynomial antiderivative in `x = X 0` on `MvPolynomial (Fin 2) ℝ`. -/
@[expose]
noncomputable def polyAntiderivX (Q : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ Q.support, monomial (m + Finsupp.single 0 1) (Q.coeff m / ((m 0 + 1 : ℕ) : ℝ))

/-- Definitional expansion of `polyAntiderivX`. -/
theorem polyAntiderivX_def (Q : MvPolynomial (Fin 2) ℝ) :
    polyAntiderivX Q =
      ∑ m ∈ Q.support, monomial (m + Finsupp.single 0 1) (Q.coeff m / ((m 0 + 1 : ℕ) : ℝ)) :=
  rfl

/-- Differentiating `polyAntiderivX Q` with respect to `x = X 0` recovers `Q`. -/
@[simp]
theorem pderiv_zero_polyAntiderivX (Q : MvPolynomial (Fin 2) ℝ) :
    pderiv 0 (polyAntiderivX Q) = Q := by
  rw [polyAntiderivX_def, map_sum]
  conv_rhs => rw [Q.as_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pderiv_monomial, add_tsub_cancel_right]
  have h0 : (m + Finsupp.single (0 : Fin 2) (1 : ℕ)) 0 = m 0 + 1 := by simp
  rw [h0, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m 0)))]

private lemma pderiv_zero_aeval_polyY (g : Polynomial ℝ) :
    pderiv 0 (Polynomial.aeval polyY g) = 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, polyY_def, pderiv_C_mul,
      Derivation.leibniz_pow, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp

/-- Characterization of `∂_x P = Q` for bivariate real polynomials: `∂_x P = Q` if and only if
`P = polyAntiderivX Q + g(y)` for some univariate polynomial `g : Polynomial ℝ`. -/
theorem pderiv_zero_eq_iff (P Q : MvPolynomial (Fin 2) ℝ) :
    pderiv 0 P = Q ↔ ∃ g : Polynomial ℝ, P = polyAntiderivX Q + Polynomial.aeval polyY g := by
  constructor
  · intro h
    have hdiff : pderiv 0 (P - polyAntiderivX Q) = 0 := by
      rw [map_sub, h, pderiv_zero_polyAntiderivX, sub_self]
    obtain ⟨g, hg⟩ := PlaneAutomorphism.exists_aeval_X_one_of_pderiv_zero_eq_zero hdiff
    exact ⟨g, by rw [polyY_def, ← hg, add_sub_cancel]⟩
  · rintro ⟨g, rfl⟩
    rw [map_add, pderiv_zero_polyAntiderivX, pderiv_zero_aeval_polyY, add_zero]

/-- Transport-operator conjugation (Lemma 2 of Braun–Llibre–Mereu): under the linear shear
`σ_β(x, y) = (x, y + β x)`, `∂_x (σ_β p) = σ_β (∂_x p + β ∂_y p)`. -/
theorem transport_operator_conj (beta : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    let σ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      aeval ![polyX, polyY + C beta * polyX]
    pderiv 0 (σ p) = σ (pderiv 0 p + C beta * pderiv 1 p) :=
  transport_pderiv_zero_conj beta p

private lemma shear_comp_neg {a b : ℝ} (hab : a + b = 0) (p : MvPolynomial (Fin 2) ℝ) :
    aeval ![polyX, polyY + C a * polyX] (aeval ![polyX, polyY + C b * polyX] p) = p :=
  AlgHom.congr_fun (by
    change (aeval ![polyX, polyY + C a * polyX]).comp
      (aeval ![polyX, polyY + C b * polyX]) = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ)
    exact algHom_ext fun i ↦ by
      fin_cases i
      · simp [polyX_def]
      · simpa [polyX_def, polyY_def] using
          show (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) + C a * X 0 + C b * X 0 = X 1 by
            rw [add_assoc, ← add_mul, ← C_add, hab, C_0, zero_mul, add_zero]) p

private lemma algHom_aeval_poly (φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ)
    (u : MvPolynomial (Fin 2) ℝ) (g : Polynomial ℝ) :
    φ (Polynomial.aeval u g) = Polynomial.aeval (φ u) g := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial n c => simp [Polynomial.aeval_monomial]

/-- Explicit integral reduction of the transport PDE `∂_x p + β ∂_y p = h` (Lemma 2 of
Braun–Llibre–Mereu): under `y ↦ y - β x`, solving `∂_x p + β ∂_y p = h` reduces to a single
`x`-integration `polyAntiderivX (σ h)` up to an arbitrary polynomial `g(y - β x)`. -/
theorem transport_equation_iff (beta : ℝ) (p h : MvPolynomial (Fin 2) ℝ) :
    let σ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      aeval ![polyX, polyY + C beta * polyX]
    let τ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
      aeval ![polyX, polyY - C beta * polyX]
    pderiv 0 p + C beta * pderiv 1 p = h ↔
      ∃ g : Polynomial ℝ,
        p = τ (polyAntiderivX (σ h)) + Polynomial.aeval (polyY - C beta * polyX) g := by
  intro σ τ
  have hτ_eq : τ = aeval ![polyX, polyY + C (-beta) * polyX] := by simp only [τ, C_neg]; ring_nf
  have hL : ∀ q, τ (σ q) = q := fun q ↦ hτ_eq ▸ shear_comp_neg (neg_add_cancel beta) q
  have hR : ∀ q, σ (τ q) = q := fun q ↦ hτ_eq ▸ shear_comp_neg (add_neg_cancel beta) q
  have hconj : pderiv 0 p + C beta * pderiv 1 p = h ↔ pderiv 0 (σ p) = σ h :=
    ⟨fun hp ↦ by rw [transport_operator_conj beta p, hp], fun hp ↦ by
      rw [transport_operator_conj beta p] at hp
      have := congr_arg τ hp; rwa [hL, hL] at this⟩
  rw [hconj, pderiv_zero_eq_iff]
  constructor
  · rintro ⟨g, hg⟩
    have h1 := congr_arg τ hg
    rw [hL, map_add, algHom_aeval_poly] at h1
    exact ⟨g, (show τ polyY = polyY - C beta * polyX by simp [τ, polyY_def]) ▸ h1⟩
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    rw [map_add, hR, algHom_aeval_poly,
      show σ (polyY - C beta * polyX) = polyY by simp [σ, polyX_def, polyY_def]]

/-! ### 4. Non-Vacuity Witnesses -/

/-- Positive witness: the harmonic oscillator `harmonicHamiltonian = (x² + y²) / 2` is a trivial
isochronous center, a global trivial isochronous center, and generates a global planar isochronous
center of period `2π`. -/
theorem harmonicHamiltonian_isGlobalIsochronous :
    IsTrivialIsochronousCenter harmonicHamiltonian ∧
      IsGlobalTrivialIsochronousCenter harmonicHamiltonian ∧
      IsGlobalPlanarIsochronousCenter
        (planarHamiltonianFieldEval harmonicHamiltonian) (0, 0) (2 * Real.pi) := by
  have hpoly : IsTrivialIsochronousCenterPoly harmonicHamiltonian polyX polyY :=
    isTrivialIsochronousCenterPoly_iff.mpr ⟨by simp, harmonicHamiltonian_def,
      by simp [polyX_def, polyY_def, Matrix.det_fin_two, pderiv_X],
      by simp [polyX_def], by simp [polyY_def]⟩
  have hinv : IsPolyInverse ![polyX, polyY] ![polyX, polyY] := by
    rw [show (![polyX, polyY] : Fin 2 → MvPolynomial (Fin 2) ℝ) = X from by
      ext i; fin_cases i <;> rfl]
    exact IsPolyInverse.refl
  obtain ⟨hg_pl, hg_tr⟩ := isGlobalPlanarIsochronousCenter_of_isPolyInverse hpoly hinv
  exact ⟨isTrivialIsochronousCenter_iff.mpr ⟨polyX, polyY, hpoly⟩, hg_tr, hg_pl⟩

/-- Negative witness: the cubic Hamiltonian `H = x³ + y³` has even system degree `2` and therefore
does not generate a trivial isochronous center. -/
theorem cubicHamiltonian_systemDegree_and_not_isTrivialIsochronousCenter :
    let H : MvPolynomial (Fin 2) ℝ := polyX ^ 3 + polyY ^ 3
    planarHamiltonianSystemDegree H = 2 ∧
      Even (planarHamiltonianSystemDegree H) ∧ ¬ IsTrivialIsochronousCenter H := by
  intro H
  have hp0 : pderiv 0 H = C (3 : ℝ) * polyX ^ 2 := by
    simp only [H, polyX_def, polyY_def, map_add, Derivation.leibniz_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_ofNat]; ring
  have hp1 : pderiv 1 H = C (3 : ℝ) * polyY ^ 2 := by
    simp only [H, polyX_def, polyY_def, map_add, Derivation.leibniz_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_ofNat]; ring
  have hsys : planarHamiltonianSystemDegree H = 2 := by
    rw [planarHamiltonianSystemDegree_eq_max_pderiv, hp0, hp1, polyX_def, polyY_def,
      totalDegree_mul_of_isDomain (by norm_num) (pow_ne_zero 2 (X_ne_zero 0)),
      totalDegree_mul_of_isDomain (by norm_num) (pow_ne_zero 2 (X_ne_zero 1)),
      totalDegree_C, zero_add, totalDegree_X_pow, totalDegree_X_pow, max_self]
  exact ⟨hsys, hsys ▸ ⟨1, rfl⟩, even_systemDegree_not_isTrivialIsochronousCenter (hsys ▸ ⟨1, rfl⟩)⟩

end Papers.arxiv_2510_25795
