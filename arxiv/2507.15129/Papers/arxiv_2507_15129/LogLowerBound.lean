module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Counting Matrices in SL3(Z)
   with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds",
   arXiv:2507.15129, https://arxiv.org/abs/2507.15129. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2507_15129.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Lower Bounds for Split Characteristic Polynomial Counts

This module constructs an explicit coprime parabolic matrix family proving that for every
$n \ge 2$ and every two-eigenvalue polynomial $p(x) = (x - 1)^a (x + 1)^b$ with $a + b = n$ and
$b$ even, the counting function $N_p(H) = \mathrm{charpolyCount}\, n\, p\, H$ satisfies
$$N_p(H) \ge \frac{1}{48} H^{\binom{n}{2}} \log H \qquad (H \ge 3).$$
In particular, $N_p(H)$ is **not** $O\bigl(H^{\binom{n}{2}}\bigr)$ as $H \to \infty$, refuting the
pure-polynomial $O(H^3)$ and $O\bigl(H^{n(n-1)/2}\bigr)$ upper bounds claimed in `arXiv:2507.15129`.

## Main declarations

* `Papers.arxiv_2507_15129.parabolic2Mat`, `Papers.arxiv_2507_15129.parabolic2SL`: explicit
  $2 \times 2$ rank-1 nilpotent perturbation $\begin{pmatrix} \varepsilon + krs & kr^2 \\
  -ks^2 & \varepsilon - krs \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ for $\varepsilon^2 = 1$.
* `Papers.arxiv_2507_15129.parabolic2_count_lower_bound`: shows at least $\frac{1}{48} H \log H$
  distinct matrices in $\mathrm{SL}_2(\mathbb{Z})$ have characteristic polynomial
  $(X - \varepsilon)^2$ and supremum height at most $H$ for all $H \ge 3$.
* `Papers.arxiv_2507_15129.splitTwoEigen_count_lower_bound_log`: extends the lower bound to
  $\frac{1}{48} H^{\binom{n}{2}} \log H$ for every $n \ge 2$, $a + b = n$, and $b$ even.
* `Papers.arxiv_2507_15129.not_isBigO_splitTwoEigen_count`: proves that
  `charpolyCount n (splitTwoEigenPoly a b) H` is not $O\bigl(H^{\binom{n}{2}}\bigr)$ as
  $H \to \infty$ whenever $n \ge 2$, $a + b = n$, and $b$ is even.

## Source correspondence

* `main.tex` lines 79--86, 163--165, 258--260, 321--342.

## Formalization Notes

Provides the quantitative $\Omega\bigl(H^{\binom{n}{2}} \log H\bigr)$ lower bound underlying the
refutations documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_15129

open Matrix Polynomial Filter Asymptotics

/-! ### Rank-2 coprime parabolic family -/

/-- Explicit $2 \times 2$ integer matrix $\begin{pmatrix} \varepsilon + krs & kr^2 \\
-ks^2 & \varepsilon - krs \end{pmatrix}$. -/
def parabolic2Mat (ε : ℤ) (k r s : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ε + (k * r * s : ℕ)
    | 0, 1 => (k * r ^ 2 : ℕ)
    | 1, 0 => -((k * s ^ 2 : ℕ) : ℤ)
    | 1, 1 => ε - (k * r * s : ℕ)

/-- Determinant of `parabolic2Mat ε k r s` equals `ε ^ 2`. -/
theorem det_parabolic2Mat (ε : ℤ) (k r s : ℕ) :
    (parabolic2Mat ε k r s).det = ε ^ 2 := by
  rw [Matrix.det_fin_two]
  dsimp [parabolic2Mat]
  ring

/-- Bundled element of $\mathrm{SL}_2(\mathbb{Z})$ associated to `parabolic2Mat` when
$\varepsilon^2 = 1$. -/
def parabolic2SL (ε : ℤ) (hε : ε ^ 2 = 1) (k r s : ℕ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨parabolic2Mat ε k r s, by rw [det_parabolic2Mat, hε]⟩

@[simp]
theorem coe_parabolic2SL (ε : ℤ) (hε : ε ^ 2 = 1) (k r s : ℕ) :
    (parabolic2SL ε hε k r s : Matrix (Fin 2) (Fin 2) ℤ) = parabolic2Mat ε k r s := by
  rfl

/-- Characteristic polynomial of `parabolic2Mat ε k r s` equals `(X - C ε) ^ 2`. -/
theorem charpoly_parabolic2Mat (ε : ℤ) (k r s : ℕ) :
    (parabolic2Mat ε k r s).charpoly = (X - C ε) ^ 2 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ 0 1 (by decide),
    Matrix.charmatrix_apply_ne _ 1 0 (by decide)]
  dsimp [parabolic2Mat]
  simp only [map_add, map_sub, map_neg, map_natCast, map_mul, map_pow]
  ring

/-- Injectivity of `(k, r, s) ↦ parabolic2Mat ε k r s` on triples with $k, r, s \ge 1$ and
$\gcd(r, s) = 1$. -/
theorem parabolic2Mat_injective_on_coprime (ε : ℤ)
    {k₁ r₁ s₁ k₂ r₂ s₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁) (hcop₁ : r₁.Coprime s₁)
    (hr₂ : 1 ≤ r₂) (hs₂ : 1 ≤ s₂) (hcop₂ : r₂.Coprime s₂)
    (hEq : parabolic2Mat ε k₁ r₁ s₁ = parabolic2Mat ε k₂ r₂ s₂) :
    k₁ = k₂ ∧ r₁ = r₂ ∧ s₁ = s₂ := by
  have h01_Z : ((k₁ * r₁ ^ 2 : ℕ) : ℤ) = ((k₂ * r₂ ^ 2 : ℕ) : ℤ) := by
    have := congrArg (fun M ↦ M 0 1) hEq
    simpa [parabolic2Mat] using this
  have h10_Z : -((k₁ * s₁ ^ 2 : ℕ) : ℤ) = -((k₂ * s₂ ^ 2 : ℕ) : ℤ) := by
    have := congrArg (fun M ↦ M 1 0) hEq
    simpa [parabolic2Mat] using this
  have h01 : k₁ * r₁ ^ 2 = k₂ * r₂ ^ 2 := Int.ofNat.inj h01_Z
  have h10 : k₁ * s₁ ^ 2 = k₂ * s₂ ^ 2 := Int.ofNat.inj (neg_inj.mp h10_Z)
  have hgcd₁ : Nat.gcd (k₁ * r₁ ^ 2) (k₁ * s₁ ^ 2) = k₁ := by
    rw [Nat.gcd_mul_left, (hcop₁.pow 2 2).gcd_eq_one, mul_one]
  have hgcd₂ : Nat.gcd (k₂ * r₂ ^ 2) (k₂ * s₂ ^ 2) = k₂ := by
    rw [Nat.gcd_mul_left, (hcop₂.pow 2 2).gcd_eq_one, mul_one]
  have hk : k₁ = k₂ := by
    rw [← hgcd₁, h01, h10, hgcd₂]
  subst hk
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := Nat.mul_left_cancel hk₁ h01
  have hs_sq : s₁ ^ 2 = s₂ ^ 2 := Nat.mul_left_cancel hk₁ h10
  have hr : r₁ = r₂ := by nlinarith
  have hs : s₁ = s₂ := by nlinarith
  exact ⟨rfl, hr, hs⟩

/-- Height bound: if $\varepsilon^2 = 1$ and $k \max(r, s)^2 + 1 \le K$, then
`infHeight (parabolic2Mat ε k r s) ≤ K`. -/
theorem infHeight_parabolic2Mat_le (ε : ℤ) (hε : ε ^ 2 = 1) {k r s K : ℕ}
    (hkK : k * (max r s) ^ 2 + 1 ≤ K) :
    infHeight (parabolic2Mat ε k r s) ≤ (K : ℝ) := by
  rw [infHeight_le_iff (Nat.cast_nonneg K)]
  have heps_lo : -1 ≤ ε := by nlinarith
  have heps_hi : ε ≤ 1 := by nlinarith
  have hr_le : r ≤ max r s := le_max_left r s
  have hs_le : s ≤ max r s := le_max_right r s
  have hkrs_nat : k * r * s + 1 ≤ K := by
    have hkrs : k * r * s ≤ k * (max r s) ^ 2 := by
      calc
        k * r * s = k * (r * s) := by ring
        _ ≤ k * (max r s * max r s) := Nat.mul_le_mul_left k (Nat.mul_le_mul hr_le hs_le)
        _ = k * (max r s) ^ 2 := by ring
    omega
  have hkr2_nat : k * r ^ 2 ≤ K :=
    (Nat.mul_le_mul_left k (Nat.pow_le_pow_left hr_le 2)).trans (by omega)
  have hks2_nat : k * s ^ 2 ≤ K :=
    (Nat.mul_le_mul_left k (Nat.pow_le_pow_left hs_le 2)).trans (by omega)
  have hkrs_Z : (k : ℤ) * (r : ℤ) * (s : ℤ) + 1 ≤ (K : ℤ) := by exact_mod_cast hkrs_nat
  have hkr2_Z : (k : ℤ) * (r : ℤ) ^ 2 ≤ (K : ℤ) := by exact_mod_cast hkr2_nat
  have hks2_Z : (k : ℤ) * (s : ℤ) ^ 2 ≤ (K : ℤ) := by exact_mod_cast hks2_nat
  have hkrs_nn : 0 ≤ (k : ℤ) * (r : ℤ) * (s : ℤ) := by positivity
  have hkr2_nn : 0 ≤ (k : ℤ) * (r : ℤ) ^ 2 := by positivity
  have hks2_nn : 0 ≤ (k : ℤ) * (s : ℤ) ^ 2 := by positivity
  intro ⟨i, hi⟩ ⟨j, hj⟩
  have hij_Z : |(parabolic2Mat ε k r s ⟨i, hi⟩ ⟨j, hj⟩)| ≤ (K : ℤ) := by
    match i, j with
    | 0, 0 =>
      dsimp [parabolic2Mat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | 0, 1 =>
      dsimp [parabolic2Mat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | 1, 0 =>
      dsimp [parabolic2Mat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | 1, 1 =>
      dsimp [parabolic2Mat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  exact_mod_cast hij_Z

/-! ### Harmonic lower bound for the coprime reciprocal-square sum -/

private theorem sum_inv_sq_le_two :
    ∀ M : ℕ, ∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 := by
  suffices hstrong :
      ∀ m : ℕ, ∑ g ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 - 1 / ((m + 1 : ℕ) : ℝ) by
    intro M
    cases M with
    | zero => simp
    | succ m =>
      have hm := hstrong m
      have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
  intro m
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
    have hstep :
        (2 - 1 / ((m + 1 : ℕ) : ℝ)) + 1 / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
          2 - 1 / ((m + 2 : ℕ) : ℝ) := by
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hdiff :
          1 / ((m + 2 : ℕ) : ℝ) ^ 2 + 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
        have hEq :
            1 / ((m + 2 : ℕ) : ℝ) ^ 2 + 1 / ((m + 2 : ℕ) : ℝ) =
              (1 + ((m + 2 : ℕ) : ℝ)) / ((m + 2 : ℕ) : ℝ) ^ 2 := by
          field_simp
        rw [hEq, div_le_div_iff₀ (by positivity) hm1]
        push_cast
        nlinarith
      linarith
    linarith

private theorem log_le_full_inv_max_sq_sum (M : ℕ) :
    Real.log ((M + 1 : ℕ) : ℝ) ≤
      ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((max ab.1 ab.2 : ℕ) : ℝ) ^ 2 := by
  let Sig : Finset (Σ _a : ℕ, ℕ) := (Finset.Icc 1 M).sigma fun a ↦ Finset.Icc 1 a
  let toProd : (Σ _a : ℕ, ℕ) → ℕ × ℕ := fun x ↦ (x.1, x.2)
  have htoProd_inj : Set.InjOn toProd Sig := by
    rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    rfl
  have htoProd_sub : Sig.image toProd ⊆ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
    intro xy hxy
    rcases Finset.mem_image.mp hxy with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hab
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨hab.1, hab.2.1, hab.2.2.trans hab.1.2⟩
  have hsig_eq :
      ∑ x ∈ Sig, (1 : ℝ) / ((max x.1 x.2 : ℕ) : ℝ) ^ 2 = (harmonic M : ℝ) := by
    rw [Finset.sum_sigma, harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
    have ha_real : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ha_pos)
    have hinner :
        ∑ b ∈ Finset.Icc 1 a, (1 : ℝ) / ((max a b : ℕ) : ℝ) ^ 2 =
          ∑ _b ∈ Finset.Icc 1 a, (1 : ℝ) / (a : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro b hb
      rw [Nat.max_eq_left (Finset.mem_Icc.mp hb).2]
    rw [hinner, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right]
    simp only [nsmul_eq_mul, Rat.cast_inv, Rat.cast_natCast]
    field_simp
  have hsum_le :
      ∑ x ∈ Sig, (1 : ℝ) / ((max x.1 x.2 : ℕ) : ℝ) ^ 2 ≤
        ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
          (1 : ℝ) / ((max ab.1 ab.2 : ℕ) : ℝ) ^ 2 := by
    calc
      ∑ x ∈ Sig, (1 : ℝ) / ((max x.1 x.2 : ℕ) : ℝ) ^ 2
          = ∑ ab ∈ Sig.image toProd, (1 : ℝ) / ((max ab.1 ab.2 : ℕ) : ℝ) ^ 2 :=
            (Finset.sum_image (f := fun ab : ℕ × ℕ ↦
              (1 : ℝ) / ((max ab.1 ab.2 : ℕ) : ℝ) ^ 2) htoProd_inj).symm
      _ ≤ ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
            (1 : ℝ) / ((max ab.1 ab.2 : ℕ) : ℝ) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg htoProd_sub ?_
            intro _ _ _
            positivity
  have hlog : Real.log ((M + 1 : ℕ) : ℝ) ≤ (harmonic M : ℝ) := by
    simpa using log_add_one_le_harmonic M
  linarith

private theorem coprime_inv_max_sq_lower_bound (M : ℕ) :
    Real.log ((M + 1 : ℕ) : ℝ) / 2 ≤
      ∑ rs ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun rs ↦ rs.1.Coprime rs.2),
        (1 : ℝ) / ((max rs.1 rs.2 : ℕ) : ℝ) ^ 2 := by
  let CopSet : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun rs ↦ rs.1.Coprime rs.2
  let FullSet : Finset (ℕ × ℕ) := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun ab ↦
    let g := Nat.gcd ab.1 ab.2
    (g, (ab.1 / g, ab.2 / g))
  have hφ_maps : ∀ ab ∈ FullSet, φ ab ∈ Finset.Icc 1 M ×ˢ CopSet := by
    intro ⟨a, b⟩ hab
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
    rcases hab with ⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩
    let g := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha1
    have hg_le_a : g ≤ a := Nat.le_of_dvd ha1 (Nat.gcd_dvd_left a b)
    have hdiv_a_pos : 0 < a / g := Nat.div_pos hg_le_a hg_pos
    have hg_le_b : g ≤ b := Nat.le_of_dvd hb1 (Nat.gcd_dvd_right a b)
    have hdiv_b_pos : 0 < b / g := Nat.div_pos hg_le_b hg_pos
    have hdiv_a_le : a / g ≤ M := (Nat.div_le_self a g).trans haM
    have hdiv_b_le : b / g ≤ M := (Nat.div_le_self b g).trans hbM
    have hcop : (a / g).Coprime (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    simp only [φ, CopSet, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hg_pos, hg_le_a.trans haM⟩, ⟨⟨hdiv_a_pos, hdiv_a_le⟩, ⟨hdiv_b_pos, hdiv_b_le⟩⟩, hcop⟩
  have hφ_inj : Set.InjOn φ FullSet := by
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
    simp only [φ, Prod.mk.injEq] at hEq
    rcases hEq with ⟨hg, hr, hs⟩
    have ha₁ : Nat.gcd a₁ b₁ * (a₁ / Nat.gcd a₁ b₁) = a₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁)
    have hb₁ : Nat.gcd a₁ b₁ * (b₁ / Nat.gcd a₁ b₁) = b₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁)
    have ha₂ : Nat.gcd a₂ b₂ * (a₂ / Nat.gcd a₂ b₂) = a₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)
    have hb₂ : Nat.gcd a₂ b₂ * (b₂ / Nat.gcd a₂ b₂) = b₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)
    ext
    · calc
        a₁ = Nat.gcd a₁ b₁ * (a₁ / Nat.gcd a₁ b₁) := ha₁.symm
        _ = Nat.gcd a₂ b₂ * (a₂ / Nat.gcd a₂ b₂) := by rw [hr, hg]
        _ = a₂ := ha₂
    · calc
        b₁ = Nat.gcd a₁ b₁ * (b₁ / Nat.gcd a₁ b₁) := hb₁.symm
        _ = Nat.gcd a₂ b₂ * (b₂ / Nat.gcd a₂ b₂) := by rw [hs, hg]
        _ = b₂ := hb₂
  let weight : ℕ × (ℕ × ℕ) → ℝ := fun grs ↦
    ((1 : ℝ) / (grs.1 : ℝ) ^ 2) * ((1 : ℝ) / ((max grs.2.1 grs.2.2 : ℕ) : ℝ) ^ 2)
  have hsum_le :
      ∑ ab ∈ FullSet, (1 : ℝ) / ((max ab.1 ab.2 : ℕ) : ℝ) ^ 2 ≤
        ∑ grs ∈ Finset.Icc 1 M ×ˢ CopSet, weight grs := by
    calc
      ∑ ab ∈ FullSet, (1 : ℝ) / ((max ab.1 ab.2 : ℕ) : ℝ) ^ 2
          = ∑ ab ∈ FullSet, weight (φ ab) := by
            refine Finset.sum_congr rfl ?_
            intro ⟨a, b⟩ _
            let g := Nat.gcd a b
            have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
            have hb_eq : b = g * (b / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
            have hmax : max a b = g * max (a / g) (b / g) := by
              conv_lhs => rw [ha_eq, hb_eq]
              exact Nat.mul_max_mul_left g (a / g) (b / g)
            dsimp [weight, φ]
            rw [hmax]
            push_cast
            ring
      _ = ∑ grs ∈ FullSet.image φ, weight grs :=
          (Finset.sum_image (f := weight) hφ_inj).symm
      _ ≤ ∑ grs ∈ Finset.Icc 1 M ×ˢ CopSet, weight grs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨ab, hab, rfl⟩
            exact hφ_maps ab hab
          · intro _ _ _
            dsimp [weight]
            positivity
  have hprod_factor :
      ∑ grs ∈ Finset.Icc 1 M ×ˢ CopSet, weight grs =
        (∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) ^ 2) *
          (∑ rs ∈ CopSet, (1 : ℝ) / ((max rs.1 rs.2 : ℕ) : ℝ) ^ 2) := by
    dsimp [weight]
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro g _
    rw [Finset.mul_sum]
  have hcop_nonneg : 0 ≤ ∑ rs ∈ CopSet, (1 : ℝ) / ((max rs.1 rs.2 : ℕ) : ℝ) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro _ _
    positivity
  have hg_le_two : ∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 := sum_inv_sq_le_two M
  have hlog := log_le_full_inv_max_sq_sum M
  have hcomb :
      Real.log ((M + 1 : ℕ) : ℝ) ≤
        2 * ∑ rs ∈ CopSet, (1 : ℝ) / ((max rs.1 rs.2 : ℕ) : ℝ) ^ 2 := by
    calc
      Real.log ((M + 1 : ℕ) : ℝ)
          ≤ ∑ ab ∈ FullSet, (1 : ℝ) / ((max ab.1 ab.2 : ℕ) : ℝ) ^ 2 := hlog
      _ ≤ (∑ g ∈ Finset.Icc 1 M, (1 : ℝ) / (g : ℝ) ^ 2) *
            (∑ rs ∈ CopSet, (1 : ℝ) / ((max rs.1 rs.2 : ℕ) : ℝ) ^ 2) := by
          rw [← hprod_factor]
          exact hsum_le
      _ ≤ 2 * ∑ rs ∈ CopSet, (1 : ℝ) / ((max rs.1 rs.2 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hg_le_two hcop_nonneg
  linarith

/-! ### Rank-2 logarithmic lower bound -/

/-- For $\varepsilon \in \{1, -1\}$ and all $H \ge 3$, at least $\frac{1}{48} H \log H$ matrices
in $\mathrm{SL}_2(\mathbb{Z})$ have characteristic polynomial $(X - \varepsilon)^2$ and supremum
height at most $H$. -/
theorem parabolic2_count_lower_bound (ε : ℤ) (hε : ε ^ 2 = 1) {H : ℝ} (hH : 3 ≤ H) :
    (1 / 48 : ℝ) * H * Real.log H ≤ (charpolyCount 2 ((X - C ε) ^ 2) H : ℝ) := by
  classical
  let K : ℕ := ⌊H⌋₊
  have hH_nonneg : 0 ≤ H := by linarith
  have hK_ge3 : 3 ≤ K := (Nat.le_floor_iff hH_nonneg).mpr (by norm_num [hH])
  have hK_le_H : (K : ℝ) ≤ H := Nat.floor_le hH_nonneg
  have hH_lt_K1 : H < (K : ℝ) + 1 := Nat.lt_floor_add_one H
  let N : ℕ := K - 1
  have hN_ge2 : 2 ≤ N := by omega
  let M : ℕ := Nat.sqrt N
  let CopSet : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun rs ↦ rs.1.Coprime rs.2
  let Triples : Finset (Σ rs : ℕ × ℕ, ℕ) :=
    CopSet.sigma fun rs ↦ Finset.Icc 1 (N / (max rs.1 rs.2) ^ 2)
  have hcard_triples :
      Triples.card = ∑ rs ∈ CopSet, N / (max rs.1 rs.2) ^ 2 := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl ?_
    intro rs _
    rw [Nat.card_Icc, Nat.add_sub_cancel_right]
  let emb : (Σ rs : ℕ × ℕ, ℕ) → SpecialLinearGroup (Fin 2) ℤ :=
    fun t ↦ parabolic2SL ε hε t.2 t.1.1 t.1.2
  have hemb_mem : ∀ t ∈ Triples,
      (emb t : Matrix (Fin 2) (Fin 2) ℤ).charpoly = (X - C ε) ^ 2 ∧
        infHeight (emb t : Matrix (Fin 2) (Fin 2) ℤ) ≤ H := by
    rintro ⟨⟨r, s⟩, k⟩ ht
    simp only [Triples, CopSet, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at ht
    rcases ht with ⟨⟨_, _⟩, ⟨_, hk_hi⟩⟩
    refine ⟨charpoly_parabolic2Mat ε k r s, ?_⟩
    have hk_mul : k * (max r s) ^ 2 ≤ N :=
      (Nat.mul_le_mul_right _ hk_hi).trans (Nat.div_mul_le_self N _)
    have hkK : k * (max r s) ^ 2 + 1 ≤ K := by omega
    exact (infHeight_parabolic2Mat_le ε hε hkK).trans hK_le_H
  have hemb_inj : Set.InjOn emb Triples := by
    rintro ⟨⟨r₁, s₁⟩, k₁⟩ ht₁ ⟨⟨r₂, s₂⟩, k₂⟩ ht₂ hEq
    have ht₁' : ⟨(r₁, s₁), k₁⟩ ∈ Triples := ht₁
    have ht₂' : ⟨(r₂, s₂), k₂⟩ ∈ Triples := ht₂
    simp only [Triples, CopSet, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at ht₁' ht₂'
    rcases ht₁' with ⟨⟨⟨⟨hr₁, _⟩, ⟨hs₁, _⟩⟩, hcop₁⟩, ⟨hk₁, _⟩⟩
    rcases ht₂' with ⟨⟨⟨⟨hr₂, _⟩, ⟨hs₂, _⟩⟩, hcop₂⟩, ⟨_, _⟩⟩
    have hMat : parabolic2Mat ε k₁ r₁ s₁ = parabolic2Mat ε k₂ r₂ s₂ :=
      congrArg Subtype.val hEq
    obtain ⟨rfl, rfl, rfl⟩ :=
      parabolic2Mat_injective_on_coprime ε hk₁ hr₁ hs₁ hcop₁ hr₂ hs₂ hcop₂ hMat
    rfl
  have hncard_ge : Triples.card ≤ charpolyCount 2 ((X - C ε) ^ 2) H := by
    rw [charpolyCount_def, ← Finset.card_image_of_injOn hemb_inj]
    rw [← Set.ncard_coe_finset (Triples.image emb)]
    refine Set.ncard_le_ncard ?_ ?_
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨t, ht, rfl⟩
      exact hemb_mem t ht
    · exact (finite_sl_infHeight_le 2 H).subset fun A hA ↦ hA.2
  have hsum_div :
      ((N : ℝ) / 2) * ∑ rs ∈ CopSet, (1 : ℝ) / ((max rs.1 rs.2 : ℕ) : ℝ) ^ 2 ≤
        (Triples.card : ℝ) := by
    rw [hcard_triples, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro ⟨r, s⟩ hrs
    simp only [CopSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hrs
    rcases hrs with ⟨⟨⟨hr1, hrM⟩, ⟨_, hsM⟩⟩, _⟩
    dsimp only
    let d : ℕ := (max r s) ^ 2
    have hd_pos : 1 ≤ d := by
      have hm_pos : 1 ≤ max r s := hr1.trans (le_max_left r s)
      exact Nat.one_le_pow 2 (max r s) hm_pos
    have hd_le_N : d ≤ N := by
      have hm_le : max r s ≤ M := max_le hrM hsM
      have hM_sq : M ^ 2 ≤ N := by simpa [sq, M] using Nat.sqrt_le N
      exact (Nat.pow_le_pow_left hm_le 2).trans hM_sq
    have hq_pos : 1 ≤ N / d := Nat.div_pos hd_le_N hd_pos
    have hdiv_nat : N ≤ 2 * (N / d) * d := by
      have hlt : N < (N / d + 1) * d := by
        rw [mul_comm]
        exact Nat.lt_mul_div_succ N hd_pos
      have h2 : N / d + 1 ≤ 2 * (N / d) := by omega
      have hmul2 : (N / d + 1) * d ≤ 2 * (N / d) * d := Nat.mul_le_mul_right d h2
      omega
    have hdiv_real : (N : ℝ) ≤ 2 * ((N / d : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast hdiv_nat
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hstep : (N : ℝ) / 2 * (1 / (d : ℝ)) ≤ ((N / d : ℕ) : ℝ) := by
      rw [div_mul_div_comm, mul_one, div_le_iff₀ (by positivity)]
      linarith
    simpa [d] using hstep
  have hN_lower : H / 3 ≤ (N : ℝ) := by
    have hNK : (N : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K)]
      simp
    linarith
  have hlog_lower : Real.log H / 4 ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
    have hK_le_sq : K ≤ (M + 1) ^ 2 := by
      have hlt : N < (M + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt N
      omega
    have hK_real : (2 / 3 : ℝ) * H ≤ (K : ℝ) := by linarith
    have hsq_real : (K : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hK_le_sq
    have hpow4 : H ≤ ((M + 1 : ℕ) : ℝ) ^ 4 := by
      have h23 : (2 / 3 : ℝ) * H ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := hK_real.trans hsq_real
      have hnonneg : 0 ≤ (2 / 3 : ℝ) * H := by positivity
      nlinarith
    have hlog_pow : Real.log H ≤ Real.log (((M + 1 : ℕ) : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) hpow4
    rw [Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hcop := coprime_inv_max_sq_lower_bound M
  have hcast_ncard : (Triples.card : ℝ) ≤ (charpolyCount 2 ((X - C ε) ^ 2) H : ℝ) := by
    exact_mod_cast hncard_ge
  have hcop_lower : Real.log H / 8 ≤ ∑ rs ∈ CopSet, (1 : ℝ) / ((max rs.1 rs.2 : ℕ) : ℝ) ^ 2 := by
    linarith
  have hcop_nn : 0 ≤ ∑ rs ∈ CopSet, (1 : ℝ) / ((max rs.1 rs.2 : ℕ) : ℝ) ^ 2 := by
    refine Finset.sum_nonneg ?_
    intro _ _
    positivity
  have hlog_nn : 0 ≤ Real.log H / 8 := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  calc
    (1 / 48 : ℝ) * H * Real.log H
        = ((H / 3) / 2) * (Real.log H / 8) := by ring
    _ ≤ ((N : ℝ) / 2) * ∑ rs ∈ CopSet, (1 : ℝ) / ((max rs.1 rs.2 : ℕ) : ℝ) ^ 2 := by
        refine mul_le_mul ?_ hcop_lower hlog_nn (by positivity)
        linarith
    _ ≤ (Triples.card : ℝ) := hsum_div
    _ ≤ (charpolyCount 2 ((X - C ε) ^ 2) H : ℝ) := hcast_ncard

/-! ### Lifting from rank 2 to general dimension $n \ge 2$ -/

private def upperOutside2 (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij ↦ ij.1 < ij.2 ∧ ¬ (ij.1.1 < 2 ∧ ij.2.1 < 2)

private theorem card_strictUpper_fin :
    ∀ n : ℕ, (Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 < ij.2).card = n.choose 2
  | 0 => by simp
  | n + 1 => by
    let S₁ : Finset (Fin (n + 1) × Fin (n + 1)) :=
      (Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 < ij.2).map
        ⟨fun ij ↦ (Fin.castSucc ij.1, Fin.castSucc ij.2), by
          intro a b h
          rcases Prod.mk.inj h with ⟨h1, h2⟩
          exact Prod.ext (Fin.castSucc_injective n h1) (Fin.castSucc_injective n h2)⟩
    let S₂ : Finset (Fin (n + 1) × Fin (n + 1)) :=
      Finset.univ.map ⟨fun i : Fin n ↦ (Fin.castSucc i, Fin.last n), by
        intro a b h
        exact Fin.castSucc_injective n (Prod.mk.inj h).1⟩
    have hpart :
        (Finset.univ.filter fun ij : Fin (n + 1) × Fin (n + 1) ↦ ij.1 < ij.2) = S₁ ∪ S₂ := by
      ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Prod.exists]
      constructor
      · intro hij
        change i < j at hij
        by_cases hj_last : j = n
        · right
          refine ⟨⟨i, by omega⟩, ?_⟩
          apply Prod.ext
          · exact Fin.ext rfl
          · exact Fin.ext hj_last.symm
        · left
          have hjn : j < n := by omega
          have hin : i < n := by omega
          refine ⟨⟨i, hin⟩, ⟨j, hjn⟩, hij, ?_⟩
          rfl
      · rintro (⟨⟨a, ha⟩, ⟨b, hb⟩, hab, hEq⟩ | ⟨⟨a, ha⟩, hEq⟩)
        · have hi_eq : a = i := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.1) hEq
          have hj_eq : b = j := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.2.1) hEq
          change i < j
          change a < b at hab
          omega
        · have hi_eq : a = i := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1.1) hEq
          have hj_eq : n = j := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.2.1) hEq
          change i < j
          omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Prod.exists] at hx₁ hx₂
      obtain ⟨_, ⟨b, hb⟩, _, rfl⟩ := hx₁
      obtain ⟨_, hEq⟩ := hx₂
      have hlast : n = b := congrArg Fin.val (Prod.mk.inj hEq).2
      omega
    rw [hpart, Finset.card_union_of_disjoint hdisj]
    simp only [S₁, S₂, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [card_strictUpper_fin n, Nat.choose_succ_succ n 1, Nat.choose_one_right]
    exact Nat.add_comm _ _

private theorem card_upperOutside2 {n : ℕ} (hn : 2 ≤ n) :
    (upperOutside2 n).card = n.choose 2 - 1 := by
  let AllUpper := Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 < ij.2
  let pair01 : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hEq : upperOutside2 n = AllUpper.erase pair01 := by
    ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    simp only [upperOutside2, AllUpper, pair01, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, Prod.mk.injEq, Fin.mk.injEq, Fin.lt_def]
    omega
  have hmem : pair01 ∈ AllUpper := by
    simp only [AllUpper, pair01, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    omega
  rw [hEq, Finset.card_erase_of_mem hmem, card_strictUpper_fin n]

private def liftEquiv2 (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))

private theorem liftEquiv2_inl_val {m : ℕ} (i : Fin 2) :
    (liftEquiv2 m (Sum.inl i)).1 = i.1 := by
  simp [liftEquiv2, finSumFinEquiv]

private theorem liftEquiv2_inr_val {m : ℕ} (j : Fin m) :
    (liftEquiv2 m (Sum.inr j)).1 = 2 + j.1 := by
  simp [liftEquiv2, finSumFinEquiv]
  omega

private def liftParabolicR {m : ℕ} (f : upperOutside2 (m + 2) → ℤ) :
    Matrix (Fin 2) (Fin m) ℤ :=
  Matrix.of fun i j ↦
    f ⟨(liftEquiv2 m (Sum.inl i), liftEquiv2 m (Sum.inr j)), by
      simp only [upperOutside2, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        liftEquiv2_inl_val, liftEquiv2_inr_val]
      omega⟩

private def liftParabolicZ {m : ℕ} (f : upperOutside2 (m + 2) → ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j ↦
    if hij : i < j then
      f ⟨(liftEquiv2 m (Sum.inr i), liftEquiv2 m (Sum.inr j)), by
        simp only [upperOutside2, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          liftEquiv2_inr_val]
        change i.1 < j.1 at hij
        omega⟩
    else 0

private def liftParabolicMat {m : ℕ}
    (P : Matrix (Fin 2) (Fin 2) ℤ) (δ : Fin m → ℤ)
    (f : upperOutside2 (m + 2) → ℤ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
  (Matrix.fromBlocks P (liftParabolicR f) 0 (Matrix.diagonal δ + liftParabolicZ f)).submatrix
    (liftEquiv2 m).symm (liftEquiv2 m).symm

private theorem det_liftParabolicMat {m : ℕ}
    (P : Matrix (Fin 2) (Fin 2) ℤ) (δ : Fin m → ℤ)
    (f : upperOutside2 (m + 2) → ℤ) :
    (liftParabolicMat P δ f).det = P.det * ∏ j : Fin m, δ j := by
  unfold liftParabolicMat
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  have htri : (Matrix.diagonal δ + liftParabolicZ f).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ (i < j) := not_lt.mpr hij.le
    simp [liftParabolicZ, Matrix.diagonal_apply_ne _ hne, hnot]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl ?_
  intro j _
  simp [liftParabolicZ]

private theorem charpoly_liftParabolicMat {m : ℕ}
    (P : Matrix (Fin 2) (Fin 2) ℤ) (δ : Fin m → ℤ)
    (f : upperOutside2 (m + 2) → ℤ) :
    (liftParabolicMat P δ f).charpoly = P.charpoly * ∏ j : Fin m, (X - C (δ j)) := by
  have hre :
      liftParabolicMat P δ f =
        Matrix.reindex (liftEquiv2 m) (liftEquiv2 m)
          (Matrix.fromBlocks P (liftParabolicR f) 0 (Matrix.diagonal δ + liftParabolicZ f)) :=
    rfl
  rw [hre, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]
  congr 1
  have htri : (Matrix.diagonal δ + liftParabolicZ f).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hnot : ¬ (i < j) := not_lt.mpr hij.le
    simp [liftParabolicZ, Matrix.diagonal_apply_ne _ hne, hnot]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  refine Finset.prod_congr rfl ?_
  intro j _
  simp [liftParabolicZ]

private theorem liftParabolicMat_injective {m : ℕ} (δ : Fin m → ℤ) :
    Function.Injective
      (fun pf : Matrix (Fin 2) (Fin 2) ℤ × (upperOutside2 (m + 2) → ℤ) ↦
        liftParabolicMat pf.1 δ pf.2) := by
  let e := liftEquiv2 m
  rintro ⟨P₁, f₁⟩ ⟨P₂, f₂⟩ hEq
  have hEntryBlock :
      ∀ su sv : Fin 2 ⊕ Fin m,
        liftParabolicMat P₁ δ f₁ (e su) (e sv) =
          liftParabolicMat P₂ δ f₂ (e su) (e sv) :=
    fun su sv ↦ congrArg (fun M ↦ M (e su) (e sv)) hEq
  have hP : P₁ = P₂ := by
    ext i j
    have h := hEntryBlock (Sum.inl i) (Sum.inl j)
    simpa [liftParabolicMat, e] using h
  have hf : f₁ = f₂ := by
    ext ⟨⟨u, v⟩, huv⟩
    obtain ⟨su, hsu⟩ := e.surjective u
    obtain ⟨sv, hsv⟩ := e.surjective v
    have huv' : (e su, e sv) ∈ upperOutside2 (m + 2) := by
      simpa [hsu, hsv] using huv
    have hsub : (⟨(u, v), huv⟩ : upperOutside2 (m + 2)) = ⟨(e su, e sv), huv'⟩ := by
      apply Subtype.ext
      exact Prod.ext hsu.symm hsv.symm
    rw [hsub]
    match su, sv with
    | Sum.inl iu, Sum.inl iv =>
      exfalso
      simp only [upperOutside2, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        e, liftEquiv2_inl_val] at huv'
      omega
    | Sum.inl iu, Sum.inr jv =>
      have h := hEntryBlock (Sum.inl iu) (Sum.inr jv)
      simpa [liftParabolicMat, liftParabolicR, e] using h
    | Sum.inr ju, Sum.inl iv =>
      exfalso
      simp only [upperOutside2, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        e, liftEquiv2_inl_val, liftEquiv2_inr_val] at huv'
      omega
    | Sum.inr ju, Sum.inr jv =>
      have hjlt : ju < jv := by
        simp only [upperOutside2, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          e, liftEquiv2_inr_val] at huv'
        change ju.1 < jv.1
        omega
      have hjne : ju ≠ jv := ne_of_lt hjlt
      have h := hEntryBlock (Sum.inr ju) (Sum.inr jv)
      simpa [liftParabolicMat, liftParabolicZ, e, Matrix.diagonal_apply_ne _ hjne, hjlt] using h
  exact Prod.ext hP hf

private theorem infHeight_liftParabolicMat_le {m : ℕ}
    {P : Matrix (Fin 2) (Fin 2) ℤ} {δ : Fin m → ℤ}
    {f : upperOutside2 (m + 2) → ℤ} {H : ℝ}
    (hH1 : 1 ≤ H) (hP : infHeight P ≤ H)
    (hδ : ∀ j, (δ j) ^ 2 = 1) (hf : ∀ x, |(f x : ℝ)| ≤ H) :
    infHeight (liftParabolicMat P δ f) ≤ H := by
  let e := liftEquiv2 m
  have hH0 : 0 ≤ H := by linarith
  rw [infHeight_le_iff hH0]
  have hP_entry := (infHeight_le_iff hH0).mp hP
  intro u v
  obtain ⟨su, rfl⟩ := e.surjective u
  obtain ⟨sv, rfl⟩ := e.surjective v
  unfold liftParabolicMat
  rw [Matrix.submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  match su, sv with
  | Sum.inl iu, Sum.inl iv => exact hP_entry iu iv
  | Sum.inl _, Sum.inr _ =>
    simp only [Matrix.fromBlocks_apply₁₂, liftParabolicR, Matrix.of_apply]
    exact hf _
  | Sum.inr _, Sum.inl _ => simp [hH0]
  | Sum.inr ju, Sum.inr jv =>
    by_cases hEq : ju = jv
    · subst hEq
      have hnot : ¬ (ju < ju) := lt_irrefl ju
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply_eq,
        liftParabolicZ, Matrix.of_apply, hnot, ↓reduceDIte, add_zero]
      have hsq : |(δ ju : ℝ)| ^ 2 = 1 := by
        rw [sq_abs]
        exact_mod_cast hδ ju
      have habs1 : |(δ ju : ℝ)| = 1 := by
        have hnn := abs_nonneg (δ ju : ℝ)
        nlinarith
      linarith
    · by_cases hlt : ju < jv
      · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.diagonal_apply_ne _ hEq,
          liftParabolicZ, Matrix.of_apply, zero_add, hlt, ↓reduceDIte]
        exact hf _
      · simp [liftParabolicZ, Matrix.diagonal_apply_ne _ hEq, hlt, hH0]

private theorem card_filter_lt_fin {m k : ℕ} (hle : k ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ j.1 < k).card = k := by
  have hEq :
      (Finset.univ.filter fun j : Fin m ↦ j.1 < k) =
        Finset.univ.map ⟨Fin.castLE hle, Fin.castLE_injective hle⟩ := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castLE]
    constructor
    · intro hjlt
      exact ⟨⟨j, hjlt⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact hx
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem card_filter_not_lt_fin {m k : ℕ} (hle : k ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ ¬ j.1 < k).card = m - k := by
  have hEq :
      (Finset.univ.filter fun j : Fin m ↦ ¬ j.1 < k) =
        Finset.univ \ (Finset.univ.filter fun j : Fin m ↦ j.1 < k) := by
    ext j
    simp
  rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    card_filter_lt_fin hle]

/-- General logarithmic lower bound: for every $n \ge 2$ and every $a, b \in \mathbb{N}$ with
$a + b = n$ and $b$ even, at least $\frac{1}{48} H^{\binom{n}{2}} \log H$ matrices in
$\mathrm{SL}_n(\mathbb{Z})$ have characteristic polynomial $(X - 1)^a (X + 1)^b$ and supremum
height at most $H$ for all $H \ge 3$. -/
theorem splitTwoEigen_count_lower_bound_log {n a b : ℕ}
    (hn : 2 ≤ n) (hab : a + b = n) (hb : Even b) {H : ℝ} (hH : 3 ≤ H) :
    (1 / 48 : ℝ) * H ^ n.choose 2 * Real.log H ≤
      (charpolyCount n (splitTwoEigenPoly a b) H : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hab_cases : 2 ≤ a ∨ 2 ≤ b := by
    rcases hb with ⟨k, hk⟩
    omega
  have hmain_of_cfg :
      ∀ (ε : ℤ) (δ : Fin m → ℤ),
        ε ^ 2 = 1 →
        (∀ j, (δ j) ^ 2 = 1) →
        (∏ j : Fin m, δ j) = 1 →
        (X - C ε) ^ 2 * (∏ j : Fin m, (X - C (δ j))) = splitTwoEigenPoly a b →
        (1 / 48 : ℝ) * H ^ (m + 2).choose 2 * Real.log H ≤
          (charpolyCount (m + 2) (splitTwoEigenPoly a b) H : ℝ) := by
    intro ε δ hε hδ_sq hδ_prod hpoly_eq
    classical
    let K : ℕ := ⌊H⌋₊
    have hH0 : 0 ≤ H := by linarith
    have hK_le_H : (K : ℝ) ≤ H := Nat.floor_le hH0
    have hH_lt_K1 : H < (K : ℝ) + 1 := Nat.lt_floor_add_one H
    let S₂ : Set (SpecialLinearGroup (Fin 2) ℤ) :=
      {P | (P : Matrix (Fin 2) (Fin 2) ℤ).charpoly = (X - C ε) ^ 2 ∧
        infHeight (P : Matrix (Fin 2) (Fin 2) ℤ) ≤ H}
    have hS₂_fin : S₂.Finite := (finite_sl_infHeight_le 2 H).subset fun _ h ↦ h.2
    let F₂ : Finset (SpecialLinearGroup (Fin 2) ℤ) := hS₂_fin.toFinset
    let Box : Finset (upperOutside2 (m + 2) → ℤ) :=
      Fintype.piFinset fun _ ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)
    let liftSL : SpecialLinearGroup (Fin 2) ℤ × (upperOutside2 (m + 2) → ℤ) →
        SpecialLinearGroup (Fin (m + 2)) ℤ := fun pf ↦
      ⟨liftParabolicMat pf.1.val δ pf.2, by
        rw [det_liftParabolicMat, pf.1.prop, hδ_prod, mul_one]⟩
    have hlift_inj : Function.Injective liftSL := by
      rintro ⟨P₁, f₁⟩ ⟨P₂, f₂⟩ hEq
      have hMat := congrArg Subtype.val hEq
      have hPair := liftParabolicMat_injective δ (a₁ := (P₁.val, f₁)) (a₂ := (P₂.val, f₂)) hMat
      rcases Prod.mk.inj hPair with ⟨hPval, hfEq⟩
      exact Prod.ext (Subtype.ext hPval) hfEq
    have hlift_mem : ∀ pf ∈ F₂ ×ˢ Box,
        (liftSL pf : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ).charpoly = splitTwoEigenPoly a b ∧
          infHeight (liftSL pf : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) ≤ H := by
      rintro ⟨P, f⟩ hpf
      rw [Finset.mem_product] at hpf
      rcases hpf with ⟨hP_mem, hf_mem⟩
      have hP_S₂ : P ∈ S₂ := hS₂_fin.mem_toFinset.mp hP_mem
      refine ⟨?_, ?_⟩
      · dsimp [liftSL]
        rw [charpoly_liftParabolicMat, hP_S₂.1, hpoly_eq]
      · dsimp [liftSL]
        refine infHeight_liftParabolicMat_le (by linarith) hP_S₂.2 hδ_sq ?_
        intro x
        have hfx : f x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := Fintype.mem_piFinset.mp hf_mem x
        rw [Finset.mem_Icc] at hfx
        have habs_Z : |f x| ≤ (K : ℤ) := abs_le.mpr hfx
        have habs_R : |(f x : ℝ)| ≤ (K : ℝ) := by exact_mod_cast habs_Z
        exact habs_R.trans hK_le_H
    have hncard_prod :
        F₂.card * Box.card ≤ charpolyCount (m + 2) (splitTwoEigenPoly a b) H := by
      rw [charpolyCount_def, ← Finset.card_product, ← Set.ncard_coe_finset (F₂ ×ˢ Box)]
      rw [← Set.ncard_image_of_injective _ hlift_inj]
      refine Set.ncard_le_ncard ?_ ?_
      · rintro A ⟨pf, hpf, rfl⟩
        exact hlift_mem pf hpf
      · exact (finite_sl_infHeight_le (m + 2) H).subset fun _ h ↦ h.2
    have hF₂_card : F₂.card = charpolyCount 2 ((X - C ε) ^ 2) H := by
      rw [charpolyCount_def, Set.ncard_eq_toFinset_card S₂ hS₂_fin]
    have hBox_card : Box.card = (2 * K + 1) ^ ((m + 2).choose 2 - 1) := by
      simp only [Box, Fintype.card_piFinset, Finset.prod_const]
      have hIcc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
        rw [Int.card_Icc]
        omega
      rw [hIcc, Finset.card_univ, Fintype.card_coe, card_upperOutside2 (by omega : 2 ≤ m + 2)]
    have h2K1_ge_H : H ≤ ((2 * K + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hpow_ge :
        H ^ ((m + 2).choose 2 - 1) ≤
          (((2 * K + 1) ^ ((m + 2).choose 2 - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ hH0 h2K1_ge_H _
    have hchoose_pos : 1 ≤ (m + 2).choose 2 := by
      have : (2 : ℕ).choose 2 ≤ (m + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
      simpa using this
    have hpow_split : H ^ (m + 2).choose 2 = H * H ^ ((m + 2).choose 2 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hchoose_pos, pow_succ']
    have h2_bound := parabolic2_count_lower_bound ε hε hH
    have hprod_real :
        (charpolyCount 2 ((X - C ε) ^ 2) H : ℝ) *
            (((2 * K + 1) ^ ((m + 2).choose 2 - 1) : ℕ) : ℝ) ≤
          (charpolyCount (m + 2) (splitTwoEigenPoly a b) H : ℝ) := by
      rw [← hF₂_card, ← hBox_card, ← Nat.cast_mul]
      exact_mod_cast hncard_prod
    calc
      (1 / 48 : ℝ) * H ^ (m + 2).choose 2 * Real.log H
          = ((1 / 48 : ℝ) * H * Real.log H) * H ^ ((m + 2).choose 2 - 1) := by
            rw [hpow_split]
            ring
      _ ≤ (charpolyCount 2 ((X - C ε) ^ 2) H : ℝ) *
            (((2 * K + 1) ^ ((m + 2).choose 2 - 1) : ℕ) : ℝ) := by
            refine mul_le_mul h2_bound hpow_ge (by positivity) (Nat.cast_nonneg _)
      _ ≤ (charpolyCount (m + 2) (splitTwoEigenPoly a b) H : ℝ) := hprod_real
  rcases hab_cases with ha2 | hb2
  · let δ : Fin m → ℤ := fun j ↦ if j.1 < a - 2 then 1 else -1
    have hδ_sq : ∀ j, (δ j) ^ 2 = 1 := by
      intro j
      dsimp [δ]
      by_cases hj : j.1 < a - 2
      · simp [hj]
      · simp [hj]
    have hle : a - 2 ≤ m := by omega
    have hcard_lt : (Finset.univ.filter fun j : Fin m ↦ j.1 < a - 2).card = a - 2 :=
      card_filter_lt_fin hle
    have hcard_ge : (Finset.univ.filter fun j : Fin m ↦ ¬ j.1 < a - 2).card = b := by
      rw [card_filter_not_lt_fin hle]
      omega
    have hδ_prod : (∏ j : Fin m, δ j) = 1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ j.1 < a - 2)]
      have hp1 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < a - 2), δ j = 1 := by
        refine Finset.prod_eq_one ?_
        intro j hj
        rw [Finset.mem_filter] at hj
        simp [δ, hj.2]
      have hp2 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < a - 2), δ j = (-1 : ℤ) ^ b := by
        calc
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < a - 2), δ j
              = ∏ _j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < a - 2), (-1 : ℤ) := by
                refine Finset.prod_congr rfl ?_
                intro j hj
                rw [Finset.mem_filter] at hj
                simp [δ, hj.2]
          _ = (-1 : ℤ) ^ b := by rw [Finset.prod_const, hcard_ge]
      rw [hp1, hp2, one_mul, hb.neg_one_pow]
    have hpoly_eq :
        (X - C (1 : ℤ)) ^ 2 * (∏ j : Fin m, (X - C (δ j))) = splitTwoEigenPoly a b := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ j.1 < a - 2)]
      have hq1 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < a - 2), (X - C (δ j)) =
            (X - 1) ^ (a - 2) := by
        calc
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < a - 2), (X - C (δ j))
              = ∏ _j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < a - 2), (X - (1 : ℤ[X])) := by
                refine Finset.prod_congr rfl ?_
                intro j hj
                rw [Finset.mem_filter] at hj
                simp [δ, hj.2]
          _ = (X - 1) ^ (a - 2) := by rw [Finset.prod_const, hcard_lt]
      have hq2 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < a - 2), (X - C (δ j)) =
            (X + 1) ^ b := by
        calc
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < a - 2), (X - C (δ j))
              = ∏ _j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < a - 2), (X + (1 : ℤ[X])) := by
                refine Finset.prod_congr rfl ?_
                intro j hj
                rw [Finset.mem_filter] at hj
                simp [δ, hj.2, sub_neg_eq_add]
          _ = (X + 1) ^ b := by rw [Finset.prod_const, hcard_ge]
      rw [hq1, hq2, splitTwoEigenPoly_def, map_one, ← mul_assoc, ← pow_add]
      have ha_add : 2 + (a - 2) = a := by omega
      rw [ha_add]
    exact hmain_of_cfg 1 δ (by norm_num) hδ_sq hδ_prod hpoly_eq
  · let δ : Fin m → ℤ := fun j ↦ if j.1 < b - 2 then -1 else 1
    have hδ_sq : ∀ j, (δ j) ^ 2 = 1 := by
      intro j
      dsimp [δ]
      by_cases hj : j.1 < b - 2
      · simp [hj]
      · simp [hj]
    have hle : b - 2 ≤ m := by omega
    have hcard_lt : (Finset.univ.filter fun j : Fin m ↦ j.1 < b - 2).card = b - 2 :=
      card_filter_lt_fin hle
    have hcard_ge : (Finset.univ.filter fun j : Fin m ↦ ¬ j.1 < b - 2).card = a := by
      rw [card_filter_not_lt_fin hle]
      omega
    have hb_sub_even : Even (b - 2) := by
      rcases hb with ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      omega
    have hδ_prod : (∏ j : Fin m, δ j) = 1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ j.1 < b - 2)]
      have hp1 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < b - 2), δ j = (-1 : ℤ) ^ (b - 2) := by
        calc
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < b - 2), δ j
              = ∏ _j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < b - 2), (-1 : ℤ) := by
                refine Finset.prod_congr rfl ?_
                intro j hj
                rw [Finset.mem_filter] at hj
                simp [δ, hj.2]
          _ = (-1 : ℤ) ^ (b - 2) := by rw [Finset.prod_const, hcard_lt]
      have hp2 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < b - 2), δ j = 1 := by
        refine Finset.prod_eq_one ?_
        intro j hj
        rw [Finset.mem_filter] at hj
        simp [δ, hj.2]
      rw [hp1, hp2, mul_one, hb_sub_even.neg_one_pow]
    have hpoly_eq :
        (X - C (-1 : ℤ)) ^ 2 * (∏ j : Fin m, (X - C (δ j))) = splitTwoEigenPoly a b := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ j.1 < b - 2)]
      have hq1 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < b - 2), (X - C (δ j)) =
            (X + 1) ^ (b - 2) := by
        calc
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < b - 2), (X - C (δ j))
              = ∏ _j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < b - 2), (X + (1 : ℤ[X])) := by
                refine Finset.prod_congr rfl ?_
                intro j hj
                rw [Finset.mem_filter] at hj
                simp [δ, hj.2, sub_neg_eq_add]
          _ = (X + 1) ^ (b - 2) := by rw [Finset.prod_const, hcard_lt]
      have hq2 :
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < b - 2), (X - C (δ j)) =
            (X - 1) ^ a := by
        calc
          ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < b - 2), (X - C (δ j))
              = ∏ _j ∈ Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < b - 2), (X - (1 : ℤ[X])) := by
                refine Finset.prod_congr rfl ?_
                intro j hj
                rw [Finset.mem_filter] at hj
                simp [δ, hj.2]
          _ = (X - 1) ^ a := by rw [Finset.prod_const, hcard_ge]
      have hXneg : X - C (-1 : ℤ) = X + 1 := by simp [sub_neg_eq_add]
      rw [hXneg, hq1, hq2, splitTwoEigenPoly_def, ← mul_assoc, ← pow_add]
      have hb_add : 2 + (b - 2) = b := by omega
      rw [hb_add, mul_comm]
    exact hmain_of_cfg (-1) δ (by norm_num) hδ_sq hδ_prod hpoly_eq

/-! ### Asymptotic non-$O(H^d)$ consequences -/

/-- Any real function satisfying $f(H) \ge c H^d \log H$ for $c > 0$ and all $H \ge 3$ fails to be
$O(H^d)$ as $H \to \infty$. -/
theorem not_isBigO_pow_of_log_lower_bound {f : ℝ → ℝ} {d : ℕ} {c : ℝ}
    (hc : 0 < c) (hlow : ∀ H : ℝ, 3 ≤ H → c * H ^ d * Real.log H ≤ f H) :
    ¬ ((fun H : ℝ ↦ f H) =O[atTop] fun H : ℝ ↦ H ^ d) := by
  intro hBigO
  rw [Asymptotics.isBigO_iff'] at hBigO
  obtain ⟨C, hC_pos, hEvC⟩ := hBigO
  have hEvLog : ∀ᶠ H : ℝ in atTop, C / c + 1 ≤ Real.log H :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (C / c + 1))
  have hEv3 : ∀ᶠ H : ℝ in atTop, (3 : ℝ) ≤ H := eventually_ge_atTop 3
  obtain ⟨H, ⟨hC_bound, hLog_bound⟩, hH3⟩ := ((hEvC.and hEvLog).and hEv3).exists
  have hHd_pos : 0 < H ^ d := pow_pos (by linarith) d
  have hf_low : c * H ^ d * (C / c + 1) ≤ f H := by
    calc
      c * H ^ d * (C / c + 1) ≤ c * H ^ d * Real.log H :=
        mul_le_mul_of_nonneg_left hLog_bound (by positivity)
      _ ≤ f H := hlow H hH3
  have hf_nonneg : 0 ≤ f H := by
    have : 0 ≤ c * H ^ d * (C / c + 1) := by positivity
    linarith
  have hf_up : f H ≤ C * H ^ d := by
    rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hHd_pos.le] at hC_bound
    exact hC_bound
  have hcontra_mul : (C + c) * H ^ d ≤ C * H ^ d := by
    have hEq : c * H ^ d * (C / c + 1) = (C + c) * H ^ d := by
      field_simp
    linarith
  have hCc : C + c ≤ C := le_of_mul_le_mul_right hcontra_mul hHd_pos
  linarith

/-- For every $n \ge 2$ and every $a, b \in \mathbb{N}$ with $a + b = n$ and $b$ even,
`charpolyCount n (splitTwoEigenPoly a b) H` is not $O\bigl(H^{\binom{n}{2}}\bigr)$ as
$H \to \infty$. -/
theorem not_isBigO_splitTwoEigen_count {n a b : ℕ}
    (hn : 2 ≤ n) (hab : a + b = n) (hb : Even b) :
    ¬ ((fun H : ℝ ↦ (charpolyCount n (splitTwoEigenPoly a b) H : ℝ)) =O[atTop]
        fun H : ℝ ↦ H ^ n.choose 2) := by
  refine not_isBigO_pow_of_log_lower_bound (c := 1 / 48) (by norm_num) ?_
  intro H hH
  exact splitTwoEigen_count_lower_bound_log hn hab hb hH

/-- Explicit negation of a uniform polynomial upper bound $N_p(H) \le C H^{\binom{n}{2}}$ on
$[H_0, \infty)$ for $n \ge 2$, $a + b = n$, and $b$ even. -/
theorem not_exists_const_pow_bound_splitTwoEigen {n a b : ℕ}
    (hn : 2 ≤ n) (hab : a + b = n) (hb : Even b) (H₀ : ℝ) :
    ¬ ∃ C > (0 : ℝ), ∀ H : ℝ, H₀ ≤ H →
        (charpolyCount n (splitTwoEigenPoly a b) H : ℝ) ≤ C * H ^ n.choose 2 := by
  rintro ⟨C, hC_pos, hbound⟩
  apply not_isBigO_splitTwoEigen_count hn hab hb
  rw [Asymptotics.isBigO_iff']
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (max H₀ 0)] with H hH
  have hH0 : H₀ ≤ H := (le_max_left H₀ 0).trans hH
  have hnn : 0 ≤ H := (le_max_right H₀ 0).trans hH
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hnn _)]
  exact hbound H hH0

end Papers.arxiv_2507_15129
