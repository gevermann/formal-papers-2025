module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Cardoso, António Machiavelo,
   "The Dedekind-Hasse Criterion in Quaternion Algebras", arXiv:2506.22651,
   https://arxiv.org/abs/2506.22651. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22651.DedekindHasse

/-!
# Finite Reduction of the Dedekind-Hasse Criterion

Formalization of the reduction of the Dedekind-Hasse PID criterion for a `ℤ`-order `H` in a
definite rational quaternion algebra $\mathbb{A} = \left(\frac{-a,-b}{\mathbb{Q}}\right)$
($a, b \in \mathbb{Q}$, $a, b > 0$) to prime-denominator elements $\delta / p$ with reduced
coordinates $|d_i| \le p/2$ and $p \mid \mathrm{N}(\delta)$, together with modulo-$pH$
invariance of the multiplier $\alpha$, verified under standard Lean axioms.

## Main definitions

* `unitNormBall`: the open reduced-norm unit ball
  $\mathcal{D}_{\mathbb{A}} = \{\rho \in \mathbb{A} \mid 0 < \mathrm{N}(\rho) < 1\}$.
* `dedekindHasseSet`: the Dedekind-Hasse set $\mathcal{S}_H$ of elements $\rho \notin H$
  admitting $\alpha, \beta \in H$ with $\alpha \rho - \beta \in \mathcal{D}_{\mathbb{A}}$.
* `basisLinComb`: integer linear combination $\sum_{i=0}^3 d_i v_i \in H$ with respect to a
  `ℤ`-basis `bH` of `H`.

## Main results

* `isPrincipalIdealRing_iff_dedekindHasseSet_eq`: `IsPrincipalIdealRing H` holds if and only if
  `dedekindHasseSet H = (H : Set ℍ[ℚ,-a,-b])ᶜ`.
* `mem_dedekindHasseSet_add_iff`, `mem_dedekindHasseSet_of_mul_mem`,
  `mem_dedekindHasseSet_iff_of_sub_mem`: invariance of `dedekindHasseSet H` under translation by
  elements of `H` and pullback under left multiplication by elements of `H`.
* `div_prime_mem_dedekindHasseSet_of_not_dvd_intNorm`: if a prime `p` does not divide
  `intNorm hH δ`, then `(p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])` automatically lies in `dedekindHasseSet H`.
* `div_prime_basisLinComb_not_mem_iff`: for a prime `p` and coordinates `|d i| ≤ p / 2`,
  `(p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b]) ∉ H` if and only if `d ≠ 0`.
* `isPrincipalIdealRing_iff_reduction_deltas`: `H` is a principal ideal ring if and only if
  `(p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b]) ∈ dedekindHasseSet H` for every prime `p` and
  nonzero `d : Fin 4 → ℤ` with `0 ≤ d 0`, `∀ i, |d i| ≤ p / 2`, and
  `(p : ℤ) ∣ intNorm hH (basisLinComb bH d)`.
* `exists_mul_sub_mem_unitNormBall_iff_of_sub_mem_prime_mul`: modulo-`pH` invariance of the
  multiplier `α` when testing `δ / p` against `unitNormBall a b`.

## Source correspondence

* `OrdersPID_ArXiv.tex` (`arXiv:2506.22651`, Section 4, lines 378–467 and 591–627): sets
  $\mathcal{D}_{\mathbb{A}}$ and $\mathcal{S}_H$, Proposition 2 (`\ref{sum_prod}`), coprime-norm
  reduction, Theorem `\ref{Reduction_deltas}`, and modulo-$pH$ $\alpha$-invariance.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2506_22651

open TauCeti.IntegralOrder

section DedekindHasseSet

variable {a b : ℚ}

/-- The open reduced-norm unit ball
`{ρ : ℍ[ℚ,-a,-b] | 0 < qNorm ρ ∧ qNorm ρ < 1}` (`\mathcal{D}_{\mathbb{A}}`). -/
def unitNormBall (a b : ℚ) : Set ℍ[ℚ,-a,-b] :=
  {ρ | 0 < qNorm ρ ∧ qNorm ρ < 1}

/-- Definitional formula for `unitNormBall`. -/
lemma unitNormBall_def (a b : ℚ) :
    unitNormBall a b = {ρ | 0 < qNorm ρ ∧ qNorm ρ < 1} :=
  rfl

/-- Membership characterization for `unitNormBall`. -/
@[simp, grind =]
theorem mem_unitNormBall_iff {ρ : ℍ[ℚ,-a,-b]} :
    ρ ∈ unitNormBall a b ↔ 0 < qNorm ρ ∧ qNorm ρ < 1 :=
  Iff.rfl

/-- The Dedekind-Hasse set `\mathcal{S}_H` of elements `ρ ∉ H` admitting `α, β : H` such that
`(α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b]) ∈ unitNormBall a b`. -/
def dedekindHasseSet (H : Subalgebra ℤ ℍ[ℚ,-a,-b]) : Set ℍ[ℚ,-a,-b] :=
  {ρ | ρ ∉ H ∧ ∃ α β : H, (α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b]) ∈ unitNormBall a b}

/-- Definitional formula for `dedekindHasseSet`. -/
lemma dedekindHasseSet_def (H : Subalgebra ℤ ℍ[ℚ,-a,-b]) :
    dedekindHasseSet H =
      {ρ | ρ ∉ H ∧ ∃ α β : H, (α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b]) ∈ unitNormBall a b} :=
  rfl

/-- Membership characterization for `dedekindHasseSet`. -/
@[simp, grind =]
theorem mem_dedekindHasseSet_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {ρ : ℍ[ℚ,-a,-b]} :
    ρ ∈ dedekindHasseSet H ↔
      ρ ∉ H ∧ ∃ α β : H, (α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b]) ∈ unitNormBall a b :=
  Iff.rfl

/-- A `ℤ`-order `H` in `ℍ[ℚ,-a,-b]` (`a, b > 0`) is a principal ideal ring if and only if
`dedekindHasseSet H` equals the complement `(H : Set ℍ[ℚ,-a,-b])ᶜ`. -/
theorem isPrincipalIdealRing_iff_dedekindHasseSet_eq (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) :
    IsPrincipalIdealRing H ↔ dedekindHasseSet H = (H : Set ℍ[ℚ,-a,-b])ᶜ := by
  rw [isPrincipalIdealRing_iff_isLeftDedekindHasse ha hb hH, isLeftDedekindHasse_iff]
  constructor
  · intro hDH
    ext ρ
    simp only [mem_dedekindHasseSet_iff, mem_unitNormBall_iff, Set.mem_compl_iff,
      SetLike.mem_coe]
    exact ⟨fun h ↦ h.1, fun hρ ↦ ⟨hρ, hDH ρ hρ⟩⟩
  · intro heq ρ hρ
    have hmem : ρ ∈ dedekindHasseSet H := by
      rw [heq]
      exact hρ
    exact (mem_dedekindHasseSet_iff.mp hmem).2

/-- Translation invariance of `dedekindHasseSet H` by elements `δ : H`. -/
theorem mem_dedekindHasseSet_add_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {ρ : ℍ[ℚ,-a,-b]}
    (hρ : ρ ∉ H) (δ : H) :
    ρ ∈ dedekindHasseSet H ↔ ρ + (δ : ℍ[ℚ,-a,-b]) ∈ dedekindHasseSet H := by
  have hρδ : ρ + (δ : ℍ[ℚ,-a,-b]) ∉ H := by
    intro hmem
    have : ρ + (δ : ℍ[ℚ,-a,-b]) - (δ : ℍ[ℚ,-a,-b]) ∈ H := H.sub_mem hmem δ.2
    rw [add_sub_cancel_right] at this
    exact hρ this
  constructor
  · rintro ⟨_, α, β, hball⟩
    refine ⟨hρδ, α, α * δ + β, ?_⟩
    have heq :
        (α : ℍ[ℚ,-a,-b]) * (ρ + (δ : ℍ[ℚ,-a,-b])) - ((α * δ + β : H) : ℍ[ℚ,-a,-b]) =
          (α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b]) := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
      noncomm_ring
    rwa [heq]
  · rintro ⟨_, α, β, hball⟩
    refine ⟨hρ, α, β - α * δ, ?_⟩
    have heq :
        (α : ℍ[ℚ,-a,-b]) * ρ - ((β - α * δ : H) : ℍ[ℚ,-a,-b]) =
          (α : ℍ[ℚ,-a,-b]) * (ρ + (δ : ℍ[ℚ,-a,-b])) - (β : ℍ[ℚ,-a,-b]) := by
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul]
      noncomm_ring
    rwa [heq]

/-- Left multiplication pullback for `dedekindHasseSet H`: if `(δ : ℍ[ℚ,-a,-b]) * ρ` lies in
`dedekindHasseSet H` and `ρ ∉ H`, then `ρ ∈ dedekindHasseSet H`. -/
theorem mem_dedekindHasseSet_of_mul_mem {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {ρ : ℍ[ℚ,-a,-b]}
    (hρ : ρ ∉ H) (δ : H) (h : (δ : ℍ[ℚ,-a,-b]) * ρ ∈ dedekindHasseSet H) :
    ρ ∈ dedekindHasseSet H := by
  obtain ⟨_, α, β, hball⟩ := mem_dedekindHasseSet_iff.mp h
  refine mem_dedekindHasseSet_iff.mpr ⟨hρ, α * δ, β, ?_⟩
  simpa only [Subalgebra.coe_mul, mul_assoc] using hball

/-- Congruence modulo `H` preserves membership in `dedekindHasseSet H`. -/
theorem mem_dedekindHasseSet_iff_of_sub_mem {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    {ρ₁ ρ₂ : ℍ[ℚ,-a,-b]} (hρ₁ : ρ₁ ∉ H) (hsub : ρ₁ - ρ₂ ∈ H) :
    ρ₁ ∈ dedekindHasseSet H ↔ ρ₂ ∈ dedekindHasseSet H := by
  have hρ₂ : ρ₂ ∉ H := by
    intro hmem
    have : (ρ₁ - ρ₂) + ρ₂ ∈ H := H.add_mem hsub hmem
    rw [sub_add_cancel] at this
    exact hρ₁ this
  let δ : H := ⟨ρ₁ - ρ₂, hsub⟩
  have heq : ρ₂ + (δ : ℍ[ℚ,-a,-b]) = ρ₁ := by
    simp [δ]
  rw [← heq]
  exact (mem_dedekindHasseSet_add_iff hρ₂ δ).symm

end DedekindHasseSet

section CoprimeNormReduction

variable {a b : ℚ}

/-- If a prime `p` does not divide `intNorm hH δ` for `δ : H`, then `(p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])`
belongs to `dedekindHasseSet H` (taking `α = starOrder hH δ` and `β` from Euclidean division of
`intNorm hH δ` by `p`). -/
theorem div_prime_mem_dedekindHasseSet_of_not_dvd_intNorm
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) {p : ℕ} (hp : Nat.Prime p) (δ : H)
    (hndvd : ¬ ((p : ℤ) ∣ intNorm hH δ)) :
    ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) ∈ dedekindHasseSet H := by
  have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_pos_int : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  have hp_ne_int : (p : ℤ) ≠ 0 := ne_of_gt hp_pos_int
  have hnot_mem : ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) ∉ H := by
    intro hmem
    let γ : H := ⟨(p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b]), hmem⟩
    have hδ_eq : δ = (p : H) * γ := by
      apply Subtype.ext
      have hp_coe : ((p : H) : ℍ[ℚ,-a,-b]) = ((p : ℚ) : ℍ[ℚ,-a,-b]) := by simp; rfl
      simp only [Subalgebra.coe_mul, hp_coe, QuaternionAlgebra.coe_mul_eq_smul, γ,
        smul_smul, mul_inv_cancel₀ hp_ne_rat, one_smul]
    have hnorm_dvd : (p : ℤ) ∣ intNorm hH δ := by
      rw [hδ_eq, intNorm_mul, intNorm_natCast]
      exact ⟨(p : ℤ) * intNorm hH γ, by ring⟩
    exact hndvd hnorm_dvd
  let n : ℤ := intNorm hH δ
  let q : ℤ := n / (p : ℤ)
  let r : ℤ := n % (p : ℤ)
  have hqr : (p : ℤ) * q + r = n := Int.mul_ediv_add_emod n (p : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg n hp_ne_int
  have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos n hp_pos_int
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr_nonneg fun hr0 ↦ hndvd ?_
    rw [← hr0, add_zero] at hqr
    exact ⟨q, hqr.symm⟩
  refine mem_dedekindHasseSet_iff.mpr ⟨hnot_mem, starOrder hH δ, (q : H), ?_⟩
  have hprod :
      (starOrder hH δ : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) -
        ((q : H) : ℍ[ℚ,-a,-b]) =
        (((r : ℚ) / (p : ℚ)) : ℍ[ℚ,-a,-b]) := by
    have h1 :
        (starOrder hH δ : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) =
          (p : ℚ)⁻¹ • ((starOrder hH δ * δ : H) : ℍ[ℚ,-a,-b]) := by
      rw [← QuaternionAlgebra.coe_mul_eq_smul, ← QuaternionAlgebra.coe_mul_eq_smul,
        ← mul_assoc, ← QuaternionAlgebra.coe_commutes (p : ℚ)⁻¹, mul_assoc,
        Subalgebra.coe_mul]
    rw [h1, starOrder_mul_eq_intNorm, coe_intCast_order, ← QuaternionAlgebra.coe_intCast,
      coe_intCast_order, ← QuaternionAlgebra.coe_intCast,
      ← QuaternionAlgebra.coe_mul_eq_smul, ← QuaternionAlgebra.coe_mul,
      ← QuaternionAlgebra.coe_sub]
    congr 1
    have hqr_rat : (p : ℚ) * (q : ℚ) + (r : ℚ) = (n : ℚ) := by exact_mod_cast hqr
    calc (p : ℚ)⁻¹ * (n : ℚ) - (q : ℚ)
        = (p : ℚ)⁻¹ * ((p : ℚ) * (q : ℚ) + (r : ℚ)) - (q : ℚ) := by rw [hqr_rat]
      _ = ((p : ℚ)⁻¹ * (p : ℚ)) * (q : ℚ) + (r : ℚ) * (p : ℚ)⁻¹ - (q : ℚ) := by ring
      _ = (r : ℚ) / (p : ℚ) := by rw [inv_mul_cancel₀ hp_ne_rat, one_mul, div_eq_mul_inv]; ring
  rw [mem_unitNormBall_iff, hprod, qNorm_coe]
  have hp_pos_rat : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hr_pos_rat : (0 : ℚ) < (r : ℚ) := Int.cast_pos.mpr hr_pos
  have hr_lt_rat : (r : ℚ) < (p : ℚ) := Int.cast_lt.mpr hr_lt
  have hdiv_pos : 0 < (r : ℚ) / (p : ℚ) := div_pos hr_pos_rat hp_pos_rat
  have hdiv_lt : (r : ℚ) / (p : ℚ) < 1 := (div_lt_one hp_pos_rat).mpr hr_lt_rat
  exact ⟨sq_pos_of_pos hdiv_pos, by nlinarith⟩

end CoprimeNormReduction

section BasisReduction

variable {a b : ℚ}

/-- Integer linear combination `∑ i, d i • bH i` in an order `H` with respect to a `ℤ`-basis
`bH : Module.Basis (Fin 4) ℤ H`. -/
noncomputable def basisLinComb {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (bH : Module.Basis (Fin 4) ℤ H)
    (d : Fin 4 → ℤ) : H :=
  ∑ i, d i • bH i

/-- Definitional formula for `basisLinComb`. -/
lemma basisLinComb_def {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (bH : Module.Basis (Fin 4) ℤ H)
    (d : Fin 4 → ℤ) :
    basisLinComb bH d = ∑ i, d i • bH i :=
  rfl

/-- Unfolding formula for `basisLinComb`. -/
@[simp, grind =]
theorem basisLinComb_apply {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (bH : Module.Basis (Fin 4) ℤ H)
    (d : Fin 4 → ℤ) :
    basisLinComb bH d = ∑ i, d i • bH i :=
  rfl

private theorem repr_basisLinComb {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (bH : Module.Basis (Fin 4) ℤ H) (d : Fin 4 → ℤ) (i : Fin 4) :
    bH.repr (basisLinComb bH d) i = d i := by
  simp only [basisLinComb, map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  simp [Finsupp.single_apply]

/-- For a prime `p` and coordinates `d : Fin 4 → ℤ` satisfying `∀ i, |d i| ≤ (p : ℤ) / 2`,
`(p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])` lies outside `H` if and only if `d ≠ 0`. -/
theorem div_prime_basisLinComb_not_mem_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (bH : Module.Basis (Fin 4) ℤ H) {p : ℕ} (hp : Nat.Prime p) {d : Fin 4 → ℤ}
    (hd : ∀ i, |d i| ≤ (p : ℤ) / 2) :
    ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) ∉ H ↔ d ≠ 0 := by
  have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_pos_int : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  constructor
  · intro hnot_mem hd0
    apply hnot_mem
    rw [hd0]
    simp
  · intro hd_ne hmem
    let γ : H := ⟨(p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b]), hmem⟩
    have hcomb_eq : basisLinComb bH d = (p : ℤ) • γ := by
      apply Subtype.ext
      have hp_coe : (((p : ℤ) : H) : ℍ[ℚ,-a,-b]) = ((p : ℚ) : ℍ[ℚ,-a,-b]) := by
        rw [coe_intCast_order, ← QuaternionAlgebra.coe_intCast, Int.cast_natCast]
      rw [zsmul_eq_mul, Subalgebra.coe_mul, hp_coe, QuaternionAlgebra.coe_mul_eq_smul]
      simp [γ, smul_smul, mul_inv_cancel₀ hp_ne_rat]
    apply hd_ne
    ext i
    have hcoord := congrArg (fun x : H ↦ bH.repr x i) hcomb_eq
    rw [repr_basisLinComb, map_zsmul, Finsupp.smul_apply, smul_eq_mul] at hcoord
    have hbound := hd i
    rw [hcoord, abs_mul, abs_of_pos hp_pos_int] at hbound
    have hci : bH.repr γ i = 0 := by
      by_contra hci_ne
      have habs_ge : 1 ≤ |bH.repr γ i| := Int.one_le_abs hci_ne
      have hmul_le : (p : ℤ) * 1 ≤ (p : ℤ) * |bH.repr γ i| :=
        Int.mul_le_mul_of_nonneg_left habs_ge hp_pos_int.le
      omega
    rw [hcoord, hci, mul_zero]
    rfl

/-- **Prime-denominator finite reduction criterion**: for `a, b > 0` and a `ℤ`-basis `bH` of an
order `H` in `ℍ[ℚ,-a,-b]` (where `d 0` gives the scalar coordinate when `bH 0 = 1`), `H` is a
principal ideal ring if and only if `(p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])` lies in
`dedekindHasseSet H` for every prime `p` and every nonzero `d : Fin 4 → ℤ` with `0 ≤ d 0`,
`∀ i, |d i| ≤ (p : ℤ) / 2`, and `(p : ℤ) ∣ intNorm hH (basisLinComb bH d)`. -/
theorem isPrincipalIdealRing_iff_reduction_deltas (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (bH : Module.Basis (Fin 4) ℤ H) :
    IsPrincipalIdealRing H ↔
      ∀ p : ℕ, Nat.Prime p → ∀ d : Fin 4 → ℤ,
        d ≠ 0 → 0 ≤ d 0 → (∀ i, |d i| ≤ (p : ℤ) / 2) →
        ((p : ℤ) ∣ intNorm hH (basisLinComb bH d)) →
        ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) ∈ dedekindHasseSet H := by
  rw [isPrincipalIdealRing_iff_dedekindHasseSet_eq ha hb hH]
  constructor
  · intro heq p hp d hd_ne _ hd_bound _
    rw [heq]
    exact (div_prime_basisLinComb_not_mem_iff bH hp hd_bound).mpr hd_ne
  · intro hred
    classical
    ext ρ
    simp only [Set.mem_compl_iff, SetLike.mem_coe]
    refine ⟨fun h ↦ (mem_dedekindHasseSet_iff.mp h).1, fun hρ ↦ ?_⟩
    let Q : ℕ → Prop := fun n ↦ 1 < n ∧ (n : ℚ) • ρ ∈ H
    have hexQ : ∃ n, Q n := exists_one_lt_nat_smul_mem hH hρ
    let n : ℕ := Nat.find hexQ
    obtain ⟨hn1, hn_mem⟩ := Nat.find_spec hexQ
    have hn_min : ∀ m : ℕ, 1 < m → (m : ℚ) • ρ ∈ H → n ≤ m := by
      intro m hm1 hm_mem
      exact Nat.find_min' hexQ ⟨hm1, hm_mem⟩
    let p : ℕ := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    let q : ℕ := n / p
    have hpq : p * q = n := Nat.mul_div_cancel' hpdvd
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hq_pos : 0 < q := by nlinarith
    let ρ' : ℍ[ℚ,-a,-b] := (q : ℚ) • ρ
    have hρ' : ρ' ∉ H := by
      intro hmem
      rcases Nat.lt_trichotomy 1 q with hq1 | hq1 | hq0
      · have hle : n ≤ q := hn_min q hq1 hmem
        nlinarith
      · simp only [ρ', ← hq1, Nat.cast_one, one_smul] at hmem
        exact hρ hmem
      · omega
    have hpρ'_mem : (p : ℚ) • ρ' ∈ H := by
      have heq : (p : ℚ) • ρ' = (n : ℚ) • ρ := by
        simp only [ρ', smul_smul]
        have hpq_rat : (p : ℚ) * (q : ℚ) = (n : ℚ) := by exact_mod_cast hpq
        rw [hpq_rat]
      rw [heq]
      exact hn_mem
    let x : H := ⟨(p : ℚ) • ρ', hpρ'_mem⟩
    have hp_pos_int : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    have hp_ne_int : (p : ℤ) ≠ 0 := ne_of_gt hp_pos_int
    have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    let d' : Fin 4 → ℤ := fun i ↦
      let r₀ := bH.repr x i % (p : ℤ)
      if r₀ ≤ (p : ℤ) / 2 then r₀ else r₀ - (p : ℤ)
    let k : Fin 4 → ℤ := fun i ↦
      let r₀ := bH.repr x i % (p : ℤ)
      if r₀ ≤ (p : ℤ) / 2 then bH.repr x i / (p : ℤ) else bH.repr x i / (p : ℤ) + 1
    have hd'_bound : ∀ i, |d' i| ≤ (p : ℤ) / 2 := by
      intro i
      dsimp only [d']
      have hr0_nonneg : 0 ≤ bH.repr x i % (p : ℤ) := Int.emod_nonneg _ hp_ne_int
      have hr0_lt : bH.repr x i % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp_pos_int
      split_ifs with hle
      · rw [abs_of_nonneg hr0_nonneg]
        exact hle
      · rw [abs_of_neg (by omega)]
        omega
    have hcoord_decomp : ∀ i, bH.repr x i = (p : ℤ) * k i + d' i := by
      intro i
      symm
      calc (p : ℤ) * k i + d' i
          = (p : ℤ) * (bH.repr x i / (p : ℤ)) + bH.repr x i % (p : ℤ) := by
              dsimp only [d', k]
              split_ifs <;> ring
        _ = bH.repr x i := Int.mul_ediv_add_emod (bH.repr x i) (p : ℤ)
    let δ' : H := basisLinComb bH d'
    let w : H := basisLinComb bH k
    have hx_decomp : x = (p : ℤ) • w + δ' := by
      apply bH.repr.injective
      ext i
      rw [map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        repr_basisLinComb, repr_basisLinComb]
      exact hcoord_decomp i
    have hρ'_sub : ρ' - ((p : ℚ)⁻¹ • (δ' : ℍ[ℚ,-a,-b])) ∈ H := by
      have h1 : (x : ℍ[ℚ,-a,-b]) = (p : ℚ) • (w : ℍ[ℚ,-a,-b]) + (δ' : ℍ[ℚ,-a,-b]) := by
        have h := congrArg (fun z : H ↦ (z : ℍ[ℚ,-a,-b])) hx_decomp
        rw [Subalgebra.coe_add, zsmul_eq_mul, Subalgebra.coe_mul, coe_intCast_order,
          ← QuaternionAlgebra.coe_intCast, Int.cast_natCast,
          QuaternionAlgebra.coe_mul_eq_smul] at h
        exact h
      have h2 : ρ' = (w : ℍ[ℚ,-a,-b]) + (p : ℚ)⁻¹ • (δ' : ℍ[ℚ,-a,-b]) := by
        calc ρ' = ((p : ℚ)⁻¹ * (p : ℚ)) • ρ' := by rw [inv_mul_cancel₀ hp_ne_rat, one_smul]
          _ = (p : ℚ)⁻¹ • (x : ℍ[ℚ,-a,-b]) := by rw [mul_smul]
          _ = (p : ℚ)⁻¹ • ((p : ℚ) • (w : ℍ[ℚ,-a,-b]) + (δ' : ℍ[ℚ,-a,-b])) := by rw [h1]
          _ = ((p : ℚ)⁻¹ * (p : ℚ)) • (w : ℍ[ℚ,-a,-b]) +
                (p : ℚ)⁻¹ • (δ' : ℍ[ℚ,-a,-b]) := by rw [smul_add, smul_smul]
          _ = (w : ℍ[ℚ,-a,-b]) + (p : ℚ)⁻¹ • (δ' : ℍ[ℚ,-a,-b]) := by
                rw [inv_mul_cancel₀ hp_ne_rat, one_smul]
      have hsub_eq : ρ' - ((p : ℚ)⁻¹ • (δ' : ℍ[ℚ,-a,-b])) = (w : ℍ[ℚ,-a,-b]) := by
        rw [h2, add_sub_cancel_right]
      rw [hsub_eq]
      exact w.2
    have hδ'_not_mem : ((p : ℚ)⁻¹ • (δ' : ℍ[ℚ,-a,-b])) ∉ H := by
      intro hmem
      have : ρ' - ((p : ℚ)⁻¹ • (δ' : ℍ[ℚ,-a,-b])) + ((p : ℚ)⁻¹ • (δ' : ℍ[ℚ,-a,-b])) ∈ H :=
        H.add_mem hρ'_sub hmem
      rw [sub_add_cancel] at this
      exact hρ' this
    have hd'_ne : d' ≠ 0 := (div_prime_basisLinComb_not_mem_iff bH hp hd'_bound).mp hδ'_not_mem
    have hδ'_mem_dh : ((p : ℚ)⁻¹ • (δ' : ℍ[ℚ,-a,-b])) ∈ dedekindHasseSet H := by
      by_cases hd0 : 0 ≤ d' 0
      · by_cases hdvd : (p : ℤ) ∣ intNorm hH δ'
        · exact hred p hp d' hd'_ne hd0 hd'_bound hdvd
        · exact div_prime_mem_dedekindHasseSet_of_not_dvd_intNorm hH hp δ' hdvd
      · let d : Fin 4 → ℤ := fun i ↦ -d' i
        have hd_ne : d ≠ 0 := by
          intro h0
          apply hd'_ne
          ext i
          have := congrFun h0 i
          simp only [d, Pi.zero_apply, neg_eq_zero] at this
          exact this
        have hd_nonneg : 0 ≤ d 0 := by
          dsimp only [d]
          omega
        have hd_bound : ∀ i, |d i| ≤ (p : ℤ) / 2 := by
          intro i
          dsimp only [d]
          rw [abs_neg]
          exact hd'_bound i
        have hcomb_neg : basisLinComb bH d = -δ' := by
          simp only [d, δ', basisLinComb_apply, neg_smul, Finset.sum_neg_distrib]
        have hneg_mem_dh : ((p : ℚ)⁻¹ • ((-δ' : H) : ℍ[ℚ,-a,-b])) ∈ dedekindHasseSet H := by
          by_cases hdvd : (p : ℤ) ∣ intNorm hH (-δ')
          · rw [← hcomb_neg] at hdvd ⊢
            exact hred p hp d hd_ne hd_nonneg hd_bound hdvd
          · exact div_prime_mem_dedekindHasseSet_of_not_dvd_intNorm hH hp (-δ') hdvd
        have hmul_eq :
            ((-1 : H) : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (δ' : ℍ[ℚ,-a,-b])) =
              ((p : ℚ)⁻¹ • ((-δ' : H) : ℍ[ℚ,-a,-b])) := by
          simp only [NegMemClass.coe_neg, OneMemClass.coe_one, smul_neg, neg_mul, one_mul]
        rw [← hmul_eq] at hneg_mem_dh
        exact mem_dedekindHasseSet_of_mul_mem hδ'_not_mem (-1 : H) hneg_mem_dh
    have hρ'_mem_dh : ρ' ∈ dedekindHasseSet H :=
      (mem_dedekindHasseSet_iff_of_sub_mem hρ' hρ'_sub).mpr hδ'_mem_dh
    have hq_mul : ((q : H) : ℍ[ℚ,-a,-b]) * ρ = ρ' := by
      have hq_coe : ((q : H) : ℍ[ℚ,-a,-b]) = ((q : ℚ) : ℍ[ℚ,-a,-b]) := by simp; rfl
      rw [hq_coe, QuaternionAlgebra.coe_mul_eq_smul]
    rw [← hq_mul] at hρ'_mem_dh
    exact mem_dedekindHasseSet_of_mul_mem hρ (q : H) hρ'_mem_dh

/-- Unnormalized prime-denominator finite reduction criterion (without restricting the sign of
`d 0`). -/
theorem isPrincipalIdealRing_iff_reduction_deltas_unnormalized (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (bH : Module.Basis (Fin 4) ℤ H) :
    IsPrincipalIdealRing H ↔
      ∀ p : ℕ, Nat.Prime p → ∀ d : Fin 4 → ℤ,
        d ≠ 0 → (∀ i, |d i| ≤ (p : ℤ) / 2) →
        ((p : ℤ) ∣ intNorm hH (basisLinComb bH d)) →
        ((p : ℚ)⁻¹ • (basisLinComb bH d : ℍ[ℚ,-a,-b])) ∈ dedekindHasseSet H := by
  constructor
  · intro hPID p hp d hd_ne hd_bound _
    rw [(isPrincipalIdealRing_iff_dedekindHasseSet_eq ha hb hH).mp hPID]
    exact (div_prime_basisLinComb_not_mem_iff bH hp hd_bound).mpr hd_ne
  · intro hred
    exact (isPrincipalIdealRing_iff_reduction_deltas ha hb hH bH).mpr
      fun p hp d hd_ne _ hd_bound hdvd ↦ hred p hp d hd_ne hd_bound hdvd

end BasisReduction

section MultiplierInvariance

variable {a b : ℚ}

/-- Modulo-`pH` invariance of the multiplier `α`: if `α - α₁ ∈ pH`, then
`(p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])` admits a translate into `unitNormBall a b` with multiplier `α` if
and only if it admits one with multiplier `α₁`. -/
theorem exists_mul_sub_mem_unitNormBall_iff_of_sub_mem_prime_mul {p : ℕ} (hp : Nat.Prime p)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} {δ α α₁ : H} (hγ : ∃ γ : H, α = α₁ + (p : H) * γ) :
    (∃ β : H,
      (α : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) - (β : ℍ[ℚ,-a,-b]) ∈
        unitNormBall a b) ↔
      (∃ β₁ : H,
        (α₁ : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) - (β₁ : ℍ[ℚ,-a,-b]) ∈
          unitNormBall a b) := by
  obtain ⟨γ, rfl⟩ := hγ
  have hp_ne_rat : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_coe : ((p : H) : ℍ[ℚ,-a,-b]) = ((p : ℚ) : ℍ[ℚ,-a,-b]) := by simp; rfl
  have hshift :
      (((p : H) * γ : H) : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) =
        ((γ * δ : H) : ℍ[ℚ,-a,-b]) := by
    rw [Subalgebra.coe_mul, hp_coe, QuaternionAlgebra.coe_mul_eq_smul,
      ← QuaternionAlgebra.coe_mul_eq_smul, ← QuaternionAlgebra.coe_mul_eq_smul,
      mul_assoc, ← mul_assoc ((p : ℚ) : ℍ[ℚ,-a,-b]),
      QuaternionAlgebra.coe_commutes (p : ℚ) (γ : ℍ[ℚ,-a,-b]), mul_assoc,
      ← mul_assoc ((p : ℚ) : ℍ[ℚ,-a,-b]), ← QuaternionAlgebra.coe_mul,
      mul_inv_cancel₀ hp_ne_rat, QuaternionAlgebra.coe_one, one_mul, Subalgebra.coe_mul]
  constructor
  · rintro ⟨β, hball⟩
    refine ⟨β - γ * δ, ?_⟩
    have heq :
        (α₁ : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) -
          ((β - γ * δ : H) : ℍ[ℚ,-a,-b]) =
          ((α₁ + (p : H) * γ : H) : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) -
            (β : ℍ[ℚ,-a,-b]) := by
      rw [Subalgebra.coe_add, add_mul, hshift, Subalgebra.coe_sub]
      noncomm_ring
    rwa [heq]
  · rintro ⟨β₁, hball⟩
    refine ⟨β₁ + γ * δ, ?_⟩
    have heq :
        ((α₁ + (p : H) * γ : H) : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) -
          ((β₁ + γ * δ : H) : ℍ[ℚ,-a,-b]) =
          (α₁ : ℍ[ℚ,-a,-b]) * ((p : ℚ)⁻¹ • (δ : ℍ[ℚ,-a,-b])) - (β₁ : ℍ[ℚ,-a,-b]) := by
      rw [Subalgebra.coe_add, add_mul, hshift, Subalgebra.coe_add]
      noncomm_ring
    rwa [heq]

end MultiplierInvariance

end Papers.arxiv_2506_22651
