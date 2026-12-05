module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Dani and Ojas Sahasrabudhe,
   "Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable
   numbers", arXiv:2512.06937 (v1, Lagrange.tex), https://arxiv.org/abs/2512.06937v1.
   Original paper copyright (c) 2025 S. G. Dani and Ojas Sahasrabudhe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2512_06937.EuclideanSubringClassification
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.EuclideanDomain

/-!
# Euclidean Domain Structure, Coprime Norm-Ratio Descent, and Congruence Obstructions

This module equips every discrete Euclidean subring $\Gamma \le \mathbb{C}$ spanning
$\mathbb{C}$ over $\mathbb{R}$ with its canonical `EuclideanDomain` instance ordered by the
complex squared norm, establishes coprime norm-ratio descent via prime factorization of norms, and
proves modular congruence obstructions excluding $n \equiv 1847 \pmod{1848}$ from the squared-norm
sets of all five discrete Euclidean subrings.

## Main declarations

* `Papers.arxiv_2512_06937.IsDiscreteEuclideanSubring.euclideanDomain`: canonical
  `EuclideanDomain Γ` instance ordered by the integer-valued complex squared norm.
* `Papers.arxiv_2512_06937.exists_mem_normSq_eq_of_coprime_div`: coprime norm-ratio descent —
  if $\|p\|^2 / \|q\|^2 = m / n$ for $p, q \in \Gamma$ ($q \ne 0$) and coprime positive integers
  $m, n$, then both $m$ and $n$ occur as squared norms of elements of $\Gamma$.
* `Papers.arxiv_2512_06937.not_exists_gaussianIntSubring_normSq_eq_of_mod_eight`,
  `Papers.arxiv_2512_06937.not_exists_zSqrtTwoISubring_normSq_eq_of_mod_eight`,
  `Papers.arxiv_2512_06937.not_exists_eisensteinIntSubring_normSq_eq_of_mod_three`,
  `Papers.arxiv_2512_06937.not_exists_zHalfOneAddSqrtSevenISubring_normSq_eq_of_mod_seven`,
  `Papers.arxiv_2512_06937.not_exists_zHalfOneAddSqrtElevenISubring_normSq_eq_of_mod_eleven`:
  quadratic non-residue obstructions to squared norms in each of the five discrete Euclidean
  subrings.
* `Papers.arxiv_2512_06937.not_exists_normSq_eq_of_mod_1848`: uniform congruence obstruction
  showing that no $n \equiv 1847 \pmod{1848}$ is the squared norm of an element in any discrete
  Euclidean subring $\Gamma \le \mathbb{C}$.

## Source correspondence

* `badcircles` (norm-ratio descent): Euclidean factorization in $\Gamma$ used to extract elements of
  squared norms $m$ and $n$ from a coprime ratio $\|p\|^2 / \|q\|^2 = m / n$.
* `rem3.12`: residue-class obstructions modulo $8$, $3$, $7$, $11$, and $\mathrm{lcm}(8, 3, 7, 11) =
  1848$ showing infinitely many positive integers are not squared norms in any discrete Euclidean
  subring $\Gamma \le \mathbb{C}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06937

open Complex

private noncomputable def natNorm (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (x : Γ) : ℕ :=
  (exists_nat_normSq Γ x).choose

private lemma natNorm_spec (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (x : Γ) :
    (natNorm Γ x : ℝ) = Complex.normSq (x : ℂ) :=
  (exists_nat_normSq Γ x).choose_spec.symm

private lemma natNorm_mul (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (x y : Γ) :
    natNorm Γ (x * y) = natNorm Γ x * natNorm Γ y := by
  have h : ((natNorm Γ (x * y) : ℕ) : ℝ) = ((natNorm Γ x * natNorm Γ y : ℕ) : ℝ) := by
    push_cast; rw [natNorm_spec, natNorm_spec, natNorm_spec, Subring.coe_mul, normSq_mul]
  exact_mod_cast h

private lemma natNorm_eq_zero_iff {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ] {x : Γ} :
    natNorm Γ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ Subtype.ext (normSq_eq_zero.mp (by rw [← natNorm_spec, h]; simp)),
    fun h ↦ by subst h; exact_mod_cast (show (natNorm Γ 0 : ℝ) = 0 by simp [natNorm_spec])⟩

private lemma natNorm_eq_one_iff {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ] {x : Γ} :
    natNorm Γ x = 1 ↔ IsUnit x := by
  rw [isUnit_iff_norm_eq_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq : ‖(x : ℂ)‖ ^ 2 = 1 := by rw [← normSq_eq_norm_sq, ← natNorm_spec, h]; simp
    nlinarith [norm_nonneg (x : ℂ)]
  · exact_mod_cast (show (natNorm Γ x : ℝ) = 1 by rw [natNorm_spec, normSq_eq_norm_sq, h]; norm_num)

private lemma natNorm_natCast (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (k : ℕ) :
    natNorm Γ k = k ^ 2 := by
  have h : ((natNorm Γ k : ℕ) : ℝ) = ((k ^ 2 : ℕ) : ℝ) := by
    rw [natNorm_spec]; push_cast; rw [normSq_eq_norm_sq, Complex.norm_natCast]
  exact_mod_cast h

private def conjElem (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (x : Γ) : Γ :=
  ⟨starRingEnd ℂ (x : ℂ), star_mem Γ x.2⟩

private lemma natNorm_conjElem (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (x : Γ) :
    natNorm Γ (conjElem Γ x) = natNorm Γ x := by
  exact_mod_cast (show (natNorm Γ (conjElem Γ x) : ℝ) = (natNorm Γ x : ℝ) by
    rw [natNorm_spec, natNorm_spec]; exact normSq_conj (x : ℂ))

private lemma mul_conjElem (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] (x : Γ) :
    x * conjElem Γ x = (natNorm Γ x : Γ) := by
  apply Subtype.ext
  change (x : ℂ) * starRingEnd ℂ (x : ℂ) = (natNorm Γ x : ℂ)
  rw [mul_conj, ← natNorm_spec]; norm_cast

/-- Canonical `EuclideanDomain` structure on any discrete Euclidean subring $\Gamma \le \mathbb{C}$,
ordered by the complex squared norm. -/
@[instance_reducible]
noncomputable def IsDiscreteEuclideanSubring.euclideanDomain (Γ : Subring ℂ)
    [IsDiscreteEuclideanSubring Γ] : EuclideanDomain Γ where
  toCommRing := inferInstance
  toNontrivial := inferInstance
  quotient a b := by
    classical
    exact if b = 0 then 0 else (exists_mem_norm_sub_lt_one Γ ((a : ℂ) / (b : ℂ))).choose
  quotient_zero _ := by simp
  remainder a b := by
    classical
    exact a - b *
      (if b = 0 then 0 else (exists_mem_norm_sub_lt_one Γ ((a : ℂ) / (b : ℂ))).choose)
  quotient_mul_add_remainder_eq a b := by ring
  r x y := natNorm Γ x < natNorm Γ y
  r_wellFounded := InvImage.wf (natNorm Γ) wellFounded_lt
  remainder_lt a {b} hb := by
    classical
    simp only [hb, ↓reduceIte]
    set q : Γ := (exists_mem_norm_sub_lt_one Γ ((a : ℂ) / (b : ℂ))).choose
    have hq : ‖(a : ℂ) / (b : ℂ) - (q : ℂ)‖ < 1 :=
      (exists_mem_norm_sub_lt_one Γ ((a : ℂ) / (b : ℂ))).choose_spec
    have hb_ne : (b : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hb
    have hb_pos : 0 < ‖(b : ℂ)‖ := norm_pos_iff.mpr hb_ne
    have hrem : ‖((a - b * q : Γ) : ℂ)‖ < ‖(b : ℂ)‖ := by
      have heq : ((a - b * q : Γ) : ℂ) = (b : ℂ) * ((a : ℂ) / (b : ℂ) - (q : ℂ)) := by
        push_cast; field_simp
      rw [heq, norm_mul]; nlinarith
    have hsq : (natNorm Γ (a - b * q) : ℝ) < (natNorm Γ b : ℝ) := by
      rw [natNorm_spec, natNorm_spec, normSq_eq_norm_sq, normSq_eq_norm_sq]
      nlinarith [norm_nonneg ((a - b * q : Γ) : ℂ)]
    exact_mod_cast hsq
  mul_left_not_lt a {b} hb := by
    rw [natNorm_mul, not_lt]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (mt natNorm_eq_zero_iff.mp hb))

private lemma dvd_or_dvd_of_irreducible {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {π a b : Γ} (hπ : Irreducible π) (hdvd : π ∣ a * b) :
    π ∣ a ∨ π ∣ b :=
  let ed := IsDiscreteEuclideanSubring.euclideanDomain Γ
  (@EuclideanDomain.dvd_or_coprime Γ ed π a hπ).imp_right fun hcop ↦
    hcop.dvd_of_dvd_mul_left hdvd

private lemma irreducible_of_natNorm_prime {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {π : Γ} {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hπ : natNorm Γ π = ℓ) :
    Irreducible π := by
  refine ⟨mt natNorm_eq_one_iff.mpr (by rw [hπ]; exact hℓ.ne_one), fun u v huv ↦ ?_⟩
  have hmul : ℓ = natNorm Γ u * natNorm Γ v := by rw [← hπ, huv, natNorm_mul]
  rcases hℓ.isUnit_or_isUnit hmul with hu | hv
  · exact Or.inl (natNorm_eq_one_iff.mp (Nat.isUnit_iff.mp hu))
  · exact Or.inr (natNorm_eq_one_iff.mp (Nat.isUnit_iff.mp hv))

private lemma exists_div_norm_of_prime_norm {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {π x : Γ} {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hπ : natNorm Γ π = ℓ) (hdvd : ℓ ∣ natNorm Γ x) :
    ∃ x₁ : Γ, ℓ * natNorm Γ x₁ = natNorm Γ x := by
  obtain ⟨k, hk⟩ := hdvd
  have hdvd_prod : π ∣ x * conjElem Γ x :=
    ⟨conjElem Γ π * (k : Γ), by
      rw [mul_conjElem, hk, Nat.cast_mul, ← hπ, ← mul_conjElem, mul_assoc]⟩
  rcases dvd_or_dvd_of_irreducible (irreducible_of_natNorm_prime hℓ hπ) hdvd_prod with
    ⟨x₁, hx₁⟩ | ⟨x₁, hx₁⟩
  · exact ⟨x₁, by rw [hx₁, natNorm_mul, hπ]⟩
  · exact ⟨x₁, by rw [← natNorm_conjElem Γ x, hx₁, natNorm_mul, hπ]⟩

private lemma irreducible_natCast_of_no_norm_eq {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hno : ¬∃ π : Γ, natNorm Γ π = ℓ) :
    Irreducible (ℓ : Γ) := by
  have hgt1 : 1 < ℓ := hℓ.one_lt
  refine ⟨mt natNorm_eq_one_iff.mpr (by rw [natNorm_natCast]; nlinarith), fun u v huv ↦ ?_⟩
  have hmul : natNorm Γ u * natNorm Γ v = ℓ ^ 2 := by
    rw [← natNorm_mul, ← huv, natNorm_natCast]
  obtain ⟨i, hi, hu_eq⟩ := (Nat.dvd_prime_pow hℓ).mp ⟨natNorm Γ v, hmul.symm⟩
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi_cases with rfl | rfl | rfl
  · exact Or.inl (natNorm_eq_one_iff.mp (by simpa using hu_eq))
  · exact (hno ⟨u, by simpa using hu_eq⟩).elim
  · rw [hu_eq] at hmul
    exact Or.inr (natNorm_eq_one_iff.mp (by nlinarith [pow_pos hℓ.pos 2]))

private lemma exists_div_norm_sq_of_no_norm_eq {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {x : Γ} {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hno : ¬∃ π : Γ, natNorm Γ π = ℓ)
    (hdvd : ℓ ∣ natNorm Γ x) :
    ∃ x₁ : Γ, ℓ ^ 2 * natNorm Γ x₁ = natNorm Γ x := by
  obtain ⟨k, hk⟩ := hdvd
  have hdvd_prod : (ℓ : Γ) ∣ x * conjElem Γ x := ⟨k, by rw [mul_conjElem, hk, Nat.cast_mul]⟩
  rcases dvd_or_dvd_of_irreducible (irreducible_natCast_of_no_norm_eq hℓ hno) hdvd_prod with
    ⟨x₁, hx₁⟩ | ⟨x₁, hx₁⟩
  · exact ⟨x₁, by rw [hx₁, natNorm_mul, natNorm_natCast]⟩
  · exact ⟨x₁, by rw [← natNorm_conjElem Γ x, hx₁, natNorm_mul, natNorm_natCast]⟩

private lemma exists_natNorm_eq_of_mul_coprime {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    ∀ d : ℕ, 0 < d → ∀ p q : Γ, natNorm Γ p = d * m → natNorm Γ q = d * n →
      (∃ α : Γ, natNorm Γ α = m) ∧ (∃ β : Γ, natNorm Γ β = n) := by
  intro d
  refine Nat.strongRecOn d fun d ih hd p q hp hq ↦ ?_
  by_cases hd1 : d = 1
  · subst hd1
    exact ⟨⟨p, by simpa using hp⟩, ⟨q, by simpa using hq⟩⟩
  · let ℓ : ℕ := d.minFac
    have hℓ_prime : Nat.Prime ℓ := Nat.minFac_prime hd1
    have hℓ_dvd_d : ℓ ∣ d := Nat.minFac_dvd d
    have hℓ_gt1 : 1 < ℓ := hℓ_prime.one_lt
    by_cases hex : ∃ π : Γ, natNorm Γ π = ℓ
    · obtain ⟨π, hπ⟩ := hex
      obtain ⟨p₁, hp₁⟩ :=
        exists_div_norm_of_prime_norm hℓ_prime hπ (hp ▸ dvd_mul_of_dvd_left hℓ_dvd_d m)
      obtain ⟨q₁, hq₁⟩ :=
        exists_div_norm_of_prime_norm hℓ_prime hπ (hq ▸ dvd_mul_of_dvd_left hℓ_dvd_d n)
      obtain ⟨d₁, hd₁⟩ := hℓ_dvd_d
      exact ih d₁ (by nlinarith) (by nlinarith) p₁ q₁ (by nlinarith) (by nlinarith)
    · obtain ⟨p₁, hp₁⟩ :=
        exists_div_norm_sq_of_no_norm_eq hℓ_prime hex (hp ▸ dvd_mul_of_dvd_left hℓ_dvd_d m)
      obtain ⟨q₁, hq₁⟩ :=
        exists_div_norm_sq_of_no_norm_eq hℓ_prime hex (hq ▸ dvd_mul_of_dvd_left hℓ_dvd_d n)
      have hdvd_gcd : ℓ ^ 2 ∣ Nat.gcd (d * m) (d * n) :=
        Nat.dvd_gcd ⟨natNorm Γ p₁, by linarith⟩ ⟨natNorm Γ q₁, by linarith⟩
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hdvd_gcd
      obtain ⟨d₁, hd₁⟩ := hdvd_gcd
      have hℓ2_gt1 : 1 < ℓ ^ 2 := by nlinarith
      exact ih d₁ (by nlinarith) (by nlinarith) p₁ q₁ (by nlinarith) (by nlinarith)

/-- Coprime norm-ratio descent: if $p, q \in \Gamma$ with $q \ne 0$ satisfy
$\|p\|^2 / \|q\|^2 = m / n$ for coprime positive integers $m, n$, then both $m$ and $n$ occur as
squared norms of elements of $\Gamma$. -/
theorem exists_mem_normSq_eq_of_coprime_div {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {p q : Γ} (hq : q ≠ 0) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hratio : ‖(p : ℂ)‖ ^ 2 / ‖(q : ℂ)‖ ^ 2 = (m : ℝ) / (n : ℝ)) :
    (∃ α : Γ, Complex.normSq (α : ℂ) = m) ∧ (∃ β : Γ, Complex.normSq (β : ℂ) = n) := by
  have hq_norm_ne : ‖(q : ℂ)‖ ^ 2 ≠ 0 := by
    rw [← normSq_eq_norm_sq]
    exact (normSq_pos.mpr (Subtype.coe_ne_coe.mpr hq)).ne'
  have hcross_real : (natNorm Γ p * n : ℝ) = (m * natNorm Γ q : ℝ) := by
    rw [natNorm_spec, natNorm_spec, normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact (div_eq_div_iff hq_norm_ne (Nat.cast_ne_zero.mpr hn.ne')).mp hratio
  have hcross : natNorm Γ p * n = m * natNorm Γ q := by exact_mod_cast hcross_real
  obtain ⟨d, hd_eq⟩ := hcop.dvd_of_dvd_mul_right ⟨natNorm Γ q, hcross⟩
  have hq_eq : natNorm Γ q = d * n :=
    Nat.eq_of_mul_eq_mul_left hm (by linear_combination -hcross + hd_eq * n)
  have hq_pos : 0 < natNorm Γ q := Nat.pos_of_ne_zero (mt natNorm_eq_zero_iff.mp hq)
  obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ :=
    exists_natNorm_eq_of_mul_coprime hcop d (by nlinarith) p q (by linarith) hq_eq
  exact ⟨⟨α, by rw [← natNorm_spec, hα]⟩, ⟨β, by rw [← natNorm_spec, hβ]⟩⟩

/-! #### Remark 3.12: quadratic non-residue congruence obstructions to norms -/

private lemma int_sq_emod_eight (x : ℤ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [sq, Int.mul_emod, ← sq]
  have hr0 : 0 ≤ x % 8 := Int.emod_nonneg x (by decide)
  have hr8 : x % 8 < 8 := Int.emod_lt_of_pos x (by decide)
  have hr :
      x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
        x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hr with h | h | h | h | h | h | h | h <;> (rw [h]; decide)

private lemma int_sq_emod_three_ne_two (x : ℤ) : x ^ 2 % 3 ≠ 2 := by
  rw [sq, Int.mul_emod, ← sq]
  have hr0 : 0 ≤ x % 3 := Int.emod_nonneg x (by decide)
  have hr3 : x % 3 < 3 := Int.emod_lt_of_pos x (by decide)
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hr with h | h | h <;> (rw [h]; decide)

private lemma int_sq_emod_seven_ne_three (x : ℤ) : x ^ 2 % 7 ≠ 3 := by
  rw [sq, Int.mul_emod, ← sq]
  have hr0 : 0 ≤ x % 7 := Int.emod_nonneg x (by decide)
  have hr7 : x % 7 < 7 := Int.emod_lt_of_pos x (by decide)
  have hr :
      x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
        x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases hr with h | h | h | h | h | h | h <;> (rw [h]; decide)

private lemma int_sq_emod_eleven_ne_seven (x : ℤ) : x ^ 2 % 11 ≠ 7 := by
  rw [sq, Int.mul_emod, ← sq]
  have hr0 : 0 ≤ x % 11 := Int.emod_nonneg x (by decide)
  have hr11 : x % 11 < 11 := Int.emod_lt_of_pos x (by decide)
  have hr :
      x % 11 = 0 ∨ x % 11 = 1 ∨ x % 11 = 2 ∨ x % 11 = 3 ∨ x % 11 = 4 ∨ x % 11 = 5 ∨
        x % 11 = 6 ∨ x % 11 = 7 ∨ x % 11 = 8 ∨ x % 11 = 9 ∨ x % 11 = 10 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h | h | h <;> (rw [h]; decide)

/-- No natural number $n \equiv 7 \pmod{8}$ is the squared norm of a Gaussian integer in
$\mathbb{Z}[i]$. -/
theorem not_exists_gaussianIntSubring_normSq_eq_of_mod_eight {n : ℕ} (hn : n % 8 = 7) :
    ¬∃ α : gaussianIntSubring, Complex.normSq (α : ℂ) = n := by
  rintro ⟨α, hα⟩
  obtain ⟨a, b, hα_eq⟩ := mem_gaussianIntSubring_iff.mp α.2
  have hsq_real : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) = (n : ℝ) := by
    rw [← hα, hα_eq, normSq_apply]; simp [sq]
  have hsq : a ^ 2 + b ^ 2 = (n : ℤ) := by exact_mod_cast hsq_real
  have ha := int_sq_emod_eight a
  have hb := int_sq_emod_eight b
  omega

/-- No natural number $n \equiv 7 \pmod{8}$ is the squared norm of an element of
$\mathbb{Z}[\sqrt{2}\,i]$. -/
theorem not_exists_zSqrtTwoISubring_normSq_eq_of_mod_eight {n : ℕ} (hn : n % 8 = 7) :
    ¬∃ α : zSqrtTwoISubring, Complex.normSq (α : ℂ) = n := by
  rintro ⟨α, hα⟩
  obtain ⟨a, b, hα_eq⟩ := mem_zSqrtTwoISubring_iff.mp α.2
  have hsq_real : ((a ^ 2 + 2 * b ^ 2 : ℤ) : ℝ) = (n : ℝ) := by
    have hre : (α : ℂ).re = a := by simp [hα_eq]
    have him : (α : ℂ).im = b * Real.sqrt 2 := by simp [hα_eq]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [← hα, normSq_apply, hre, him]; push_cast
    calc (a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2
        = a * a + (Real.sqrt 2 * Real.sqrt 2) * (b * b) := by rw [h2]; ring
      _ = a * a + b * Real.sqrt 2 * (b * Real.sqrt 2) := by ring
  have hsq : a ^ 2 + 2 * b ^ 2 = (n : ℤ) := by exact_mod_cast hsq_real
  have ha := int_sq_emod_eight a
  have hb := int_sq_emod_eight b
  omega

private lemma four_mul_normSq_half {d : ℕ} {a b : ℤ} {z : ℂ}
    (hz : z = (a : ℂ) + (b : ℂ) * ((1 + (Real.sqrt d : ℂ) * Complex.I) / 2)) :
    4 * Complex.normSq z = (((2 * a + b) ^ 2 + (d : ℤ) * b ^ 2 : ℤ) : ℝ) := by
  have hre : z.re = a + (b : ℝ) / 2 := by simp [hz, add_div]; ring
  have him : z.im = (b : ℝ) * Real.sqrt d / 2 := by simp [hz, add_div]; ring
  have hd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  rw [normSq_apply, hre, him]; push_cast
  calc 4 * (((a : ℝ) + b / 2) * (a + b / 2) + b * Real.sqrt d / 2 * (b * Real.sqrt d / 2))
      = (2 * (a : ℝ) + b) ^ 2 + (Real.sqrt d * Real.sqrt d) * (b : ℝ) ^ 2 := by ring
    _ = (2 * (a : ℝ) + b) ^ 2 + d * (b : ℝ) ^ 2 := by rw [hd]

/-- No natural number $n \equiv 2 \pmod{3}$ is the squared norm of an Eisenstein integer in
$\mathbb{Z}[\frac{1}{2}(1 + \sqrt{3}\,i)]$. -/
theorem not_exists_eisensteinIntSubring_normSq_eq_of_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ¬∃ α : eisensteinIntSubring, Complex.normSq (α : ℂ) = n := by
  rintro ⟨α, hα⟩
  obtain ⟨a, b, hα_eq⟩ := mem_eisensteinIntSubring_iff.mp α.2
  have h4_real : (((2 * a + b) ^ 2 + 3 * b ^ 2 : ℤ) : ℝ) = (4 * (n : ℤ) : ℝ) := by
    simpa [hα] using (four_mul_normSq_half hα_eq).symm
  have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 * (n : ℤ) := by exact_mod_cast h4_real
  have hne := int_sq_emod_three_ne_two (2 * a + b)
  omega

/-- No natural number $n \equiv 6 \pmod{7}$ is the squared norm of an element of
$\mathbb{Z}[\frac{1}{2}(1 + \sqrt{7}\,i)]$. -/
theorem not_exists_zHalfOneAddSqrtSevenISubring_normSq_eq_of_mod_seven {n : ℕ} (hn : n % 7 = 6) :
    ¬∃ α : zHalfOneAddSqrtSevenISubring, Complex.normSq (α : ℂ) = n := by
  rintro ⟨α, hα⟩
  obtain ⟨a, b, hα_eq⟩ := mem_zHalfOneAddSqrtSevenISubring_iff.mp α.2
  have h4_real : (((2 * a + b) ^ 2 + 7 * b ^ 2 : ℤ) : ℝ) = (4 * (n : ℤ) : ℝ) := by
    simpa [hα] using (four_mul_normSq_half hα_eq).symm
  have h4 : (2 * a + b) ^ 2 + 7 * b ^ 2 = 4 * (n : ℤ) := by exact_mod_cast h4_real
  have hne := int_sq_emod_seven_ne_three (2 * a + b)
  omega

/-- No natural number $n \equiv 10 \pmod{11}$ is the squared norm of an element of
$\mathbb{Z}[\frac{1}{2}(1 + \sqrt{11}\,i)]$. -/
theorem not_exists_zHalfOneAddSqrtElevenISubring_normSq_eq_of_mod_eleven {n : ℕ}
    (hn : n % 11 = 10) :
    ¬∃ α : zHalfOneAddSqrtElevenISubring, Complex.normSq (α : ℂ) = n := by
  rintro ⟨α, hα⟩
  obtain ⟨a, b, hα_eq⟩ := mem_zHalfOneAddSqrtElevenISubring_iff.mp α.2
  have h4_real : (((2 * a + b) ^ 2 + 11 * b ^ 2 : ℤ) : ℝ) = (4 * (n : ℤ) : ℝ) := by
    simpa [hα] using (four_mul_normSq_half hα_eq).symm
  have h4 : (2 * a + b) ^ 2 + 11 * b ^ 2 = 4 * (n : ℤ) := by exact_mod_cast h4_real
  have hne := int_sq_emod_eleven_ne_seven (2 * a + b)
  omega

/-- For any discrete Euclidean subring $\Gamma \le \mathbb{C}$ and any natural number
$n \equiv 1847 \pmod{1848}$, $n$ is not the squared norm of any element of $\Gamma$. -/
theorem not_exists_normSq_eq_of_mod_1848 (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ]
    {n : ℕ} (hn : n % 1848 = 1847) :
    ¬∃ α : Γ, Complex.normSq (α : ℂ) = n := by
  rcases (isDiscreteEuclideanSubring_iff Γ).mp ‹_› with rfl | rfl | rfl | rfl | rfl
  · exact not_exists_gaussianIntSubring_normSq_eq_of_mod_eight (by omega)
  · exact not_exists_zSqrtTwoISubring_normSq_eq_of_mod_eight (by omega)
  · exact not_exists_eisensteinIntSubring_normSq_eq_of_mod_three (by omega)
  · exact not_exists_zHalfOneAddSqrtSevenISubring_normSq_eq_of_mod_seven (by omega)
  · exact not_exists_zHalfOneAddSqrtElevenISubring_normSq_eq_of_mod_eleven (by omega)

end Papers.arxiv_2512_06937

end
