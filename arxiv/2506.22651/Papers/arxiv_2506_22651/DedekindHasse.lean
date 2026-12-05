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

public import Papers.arxiv_2506_22651.Basic
public import TauCeti.RingTheory.IntegralOrder.Maximal

/-!
# The Dedekind-Hasse Criterion for Definite Rational Quaternion Orders

Formalization of the Dedekind-Hasse principal ideal domain criterion for orders $H$ in definite
rational quaternion algebras $\mathbb{A} = \left(\frac{-a,-b}{\mathbb{Q}}\right)$
($a, b \in \mathbb{Q}$, $a, b > 0$), together with its consequences for norm-Euclidean orders and
maximal orders, verified under standard Lean axioms.

## Main definitions

* `IsLeftDedekindHasse`: the left Dedekind-Hasse condition on a `ℤ`-subalgebra `H` of
  `ℍ[ℚ,-a,-b]`: for every `ρ ∉ H`, there exist `α, β : H` with `0 < qNorm (α * ρ - β) < 1`.
* `IsRightDedekindHasse`: the right Dedekind-Hasse condition on `H`: for every `ρ ∉ H`, there exist
  `α, β : H` with `0 < qNorm (ρ * α - β) < 1`.
* `IsNormEuclidean`: the norm-Euclidean condition on `H`: for every `ρ : ℍ[ℚ,-a,-b]`, there exists
  `β : H` with `qNorm (ρ - β) < 1`.

## Main results

* `isLeftDedekindHasse_iff_isRightDedekindHasse`: equivalence of the left and right Dedekind-Hasse
  criteria for any `ℤ`-order `H` in `ℍ[ℚ,-a,-b]`, via quaternion conjugation.
* `isPrincipalIdealRing_iff_isLeftDedekindHasse`: a `ℤ`-order `H` in `ℍ[ℚ,-a,-b]` (`a, b > 0`) is
  a left principal ideal ring (`IsPrincipalIdealRing H`) if and only if it satisfies
  `IsLeftDedekindHasse H`.
* `isPrincipalIdealRing_mulOpposite_iff_isRightDedekindHasse`: right-PID characterization
  `IsPrincipalIdealRing Hᵐᵒᵖ ↔ IsRightDedekindHasse H`.
* `IsNormEuclidean.isLeftDedekindHasse`, `IsNormEuclidean.isPrincipalIdealRing`: every
  norm-Euclidean `ℤ`-order in `ℍ[ℚ,-a,-b]` (`a, b > 0`) satisfies the Dedekind-Hasse criterion and
  is therefore a left and right principal ideal ring.
* `isMaximalOrder_of_isPrincipalIdealRing`: every principal ideal `ℤ`-order in `ℍ[ℚ,-a,-b]`
  (`a, b > 0`) is a maximal `ℤ`-order (`TauCeti.IntegralOrder.IsMaximalOrder ℚ H`).

## Source correspondence

* `OrdersPID_ArXiv.tex` (`arXiv:2506.22651`, Section 3, lines 290–377): Dedekind-Hasse PID
  criterion (`\ref{PID_criterion}`), right-PID remark, norm-Euclidean remark, and maximality of
  PID orders.
-/

@[expose] public section

open scoped Quaternion

namespace Papers.arxiv_2506_22651

open TauCeti.IntegralOrder

section CriterionDefinitions

variable {a b : ℚ}

/-- Left Dedekind-Hasse criterion for a `ℤ`-subalgebra `H` in `ℍ[ℚ,-a,-b]`: for every
`ρ ∉ H`, there exist `α, β : H` such that
`0 < qNorm ((α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b])) < 1`. -/
def IsLeftDedekindHasse (H : Subalgebra ℤ ℍ[ℚ,-a,-b]) : Prop :=
  ∀ ρ : ℍ[ℚ,-a,-b], ρ ∉ H →
    ∃ α β : H,
      0 < qNorm ((α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b])) ∧
        qNorm ((α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b])) < 1

/-- Definitional formula for `IsLeftDedekindHasse`. -/
lemma isLeftDedekindHasse_def (H : Subalgebra ℤ ℍ[ℚ,-a,-b]) :
    IsLeftDedekindHasse H =
      ∀ ρ : ℍ[ℚ,-a,-b], ρ ∉ H →
        ∃ α β : H,
          0 < qNorm ((α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b])) ∧
            qNorm ((α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b])) < 1 :=
  rfl

/-- Unfolding characterization of `IsLeftDedekindHasse`. -/
@[simp, grind =]
theorem isLeftDedekindHasse_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} :
    IsLeftDedekindHasse H ↔
      ∀ ρ : ℍ[ℚ,-a,-b], ρ ∉ H →
        ∃ α β : H,
          0 < qNorm ((α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b])) ∧
            qNorm ((α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b])) < 1 :=
  Iff.rfl

/-- Right Dedekind-Hasse criterion for a `ℤ`-subalgebra `H` in `ℍ[ℚ,-a,-b]`: for every
`ρ ∉ H`, there exist `α, β : H` such that
`0 < qNorm (ρ * (α : ℍ[ℚ,-a,-b]) - (β : ℍ[ℚ,-a,-b])) < 1`. -/
def IsRightDedekindHasse (H : Subalgebra ℤ ℍ[ℚ,-a,-b]) : Prop :=
  ∀ ρ : ℍ[ℚ,-a,-b], ρ ∉ H →
    ∃ α β : H,
      0 < qNorm (ρ * (α : ℍ[ℚ,-a,-b]) - (β : ℍ[ℚ,-a,-b])) ∧
        qNorm (ρ * (α : ℍ[ℚ,-a,-b]) - (β : ℍ[ℚ,-a,-b])) < 1

/-- Definitional formula for `IsRightDedekindHasse`. -/
lemma isRightDedekindHasse_def (H : Subalgebra ℤ ℍ[ℚ,-a,-b]) :
    IsRightDedekindHasse H =
      ∀ ρ : ℍ[ℚ,-a,-b], ρ ∉ H →
        ∃ α β : H,
          0 < qNorm (ρ * (α : ℍ[ℚ,-a,-b]) - (β : ℍ[ℚ,-a,-b])) ∧
            qNorm (ρ * (α : ℍ[ℚ,-a,-b]) - (β : ℍ[ℚ,-a,-b])) < 1 :=
  rfl

/-- Unfolding characterization of `IsRightDedekindHasse`. -/
@[simp, grind =]
theorem isRightDedekindHasse_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} :
    IsRightDedekindHasse H ↔
      ∀ ρ : ℍ[ℚ,-a,-b], ρ ∉ H →
        ∃ α β : H,
          0 < qNorm (ρ * (α : ℍ[ℚ,-a,-b]) - (β : ℍ[ℚ,-a,-b])) ∧
            qNorm (ρ * (α : ℍ[ℚ,-a,-b]) - (β : ℍ[ℚ,-a,-b])) < 1 :=
  Iff.rfl

/-- For any `ℤ`-order `H` in `ℍ[ℚ,-a,-b]`, the left and right Dedekind-Hasse criteria are
equivalent via quaternion conjugation `star`. -/
theorem isLeftDedekindHasse_iff_isRightDedekindHasse {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) :
    IsLeftDedekindHasse H ↔ IsRightDedekindHasse H := by
  have hstar_not_mem : ∀ {ρ : ℍ[ℚ,-a,-b]}, ρ ∉ H → star ρ ∉ H := by
    intro ρ hρ hstar
    have hρ' : star (star ρ) ∈ H := star_mem_of_isOrder hH hstar
    rw [star_star] at hρ'
    exact hρ hρ'
  constructor
  · intro hL ρ hρ
    obtain ⟨α, β, hpos, hlt⟩ := hL (star ρ) (hstar_not_mem hρ)
    have hconj :
        star ((α : ℍ[ℚ,-a,-b]) * star ρ - (β : ℍ[ℚ,-a,-b])) =
          ρ * (starOrder hH α : ℍ[ℚ,-a,-b]) - (starOrder hH β : ℍ[ℚ,-a,-b]) := by
      simp only [star_sub, star_mul, star_star, coe_starOrder]
    refine ⟨starOrder hH α, starOrder hH β, ?_, ?_⟩
    · rw [← hconj, qNorm_star]
      exact hpos
    · rw [← hconj, qNorm_star]
      exact hlt
  · intro hR ρ hρ
    obtain ⟨α, β, hpos, hlt⟩ := hR (star ρ) (hstar_not_mem hρ)
    have hconj :
        star (star ρ * (α : ℍ[ℚ,-a,-b]) - (β : ℍ[ℚ,-a,-b])) =
          (starOrder hH α : ℍ[ℚ,-a,-b]) * ρ - (starOrder hH β : ℍ[ℚ,-a,-b]) := by
      simp only [star_sub, star_mul, star_star, coe_starOrder]
    refine ⟨starOrder hH α, starOrder hH β, ?_, ?_⟩
    · rw [← hconj, qNorm_star]
      exact hpos
    · rw [← hconj, qNorm_star]
      exact hlt

end CriterionDefinitions

section PIDCriterion

variable {a b : ℚ}

private theorem natNorm_natCast (ha : 0 < a) (hb : 0 < b) {H : Subalgebra ℤ ℍ[ℚ,-a,-b]}
    (hH : IsOrder ℚ H) (n : ℕ) :
    natNorm hH (n : H) = n ^ 2 := by
  apply Int.ofNat.inj
  simp [coe_natNorm ha hb hH]

/-- **Dedekind-Hasse criterion for left principal ideal orders**: for `a, b > 0`, a `ℤ`-order `H`
in `ℍ[ℚ,-a,-b]` is a left principal ideal ring (`IsPrincipalIdealRing H`) if and only if for
every `ρ ∉ H` there exist `α, β : H` with
`0 < qNorm ((α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b])) < 1`. -/
theorem isPrincipalIdealRing_iff_isLeftDedekindHasse (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) :
    IsPrincipalIdealRing H ↔ IsLeftDedekindHasse H := by
  constructor
  · intro hPID ρ hρ
    obtain ⟨n, hn1, hnρ⟩ := exists_one_lt_nat_smul_mem hH hρ
    let x : H := ⟨(n : ℚ) • ρ, hnρ⟩
    let nH : H := (n : H)
    let I : Ideal H := Ideal.span ({nH, x} : Set H)
    obtain ⟨γ, hγ⟩ := hPID.principal I
    have hγ_mem : γ ∈ Submodule.span H ({nH, x} : Set H) := by
      change γ ∈ I
      rw [hγ]
      exact Submodule.mem_span_singleton_self γ
    obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp hγ_mem
    have hn_norm : natNorm hH nH = n ^ 2 := natNorm_natCast ha hb hH n
    have hn_ne : nH ≠ 0 := by
      intro h0
      have : natNorm hH nH = 0 := by rw [h0, natNorm_zero]
      rw [hn_norm] at this
      nlinarith
    have hn_mem : nH ∈ Submodule.span H {γ} := by
      rw [← hγ]
      exact Ideal.subset_span (by simp)
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hn_mem
    have hγ_ne : γ ≠ 0 := by
      intro h0
      rw [h0, smul_eq_mul, mul_zero] at hq
      exact hn_ne hq.symm
    have hq_mul : natNorm hH q * natNorm hH γ = n ^ 2 := by
      rw [← natNorm_mul ha hb hH, ← smul_eq_mul, hq, hn_norm]
    have hγ_pos : 0 < natNorm hH γ := natNorm_pos_of_ne_zero ha hb hH hγ_ne
    have hγ_le : natNorm hH γ ≤ n ^ 2 := by
      have hq_pos : 0 < natNorm hH q := by
        by_contra hq0
        have : natNorm hH q = 0 := by omega
        rw [this, zero_mul] at hq_mul
        nlinarith
      nlinarith
    have hγ_lt : natNorm hH γ < n ^ 2 := by
      refine lt_of_le_of_ne hγ_le fun hγ_eq ↦ ?_
      have hq_one : natNorm hH q = 1 := by
        rw [hγ_eq] at hq_mul
        exact Nat.eq_of_mul_eq_mul_right (by nlinarith) (hq_mul.trans (one_mul _).symm)
      obtain ⟨uq, huq⟩ := (isUnit_iff_natNorm_eq_one ha hb hH).mpr hq_one
      have hx_mem : x ∈ Submodule.span H {γ} := by
        rw [← hγ]
        exact Ideal.subset_span (by simp)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx_mem
      let c : H := r * ↑uq⁻¹
      have hc_mul : c * nH = x := by
        calc (r * ↑uq⁻¹) * nH
            = (r * ↑uq⁻¹) * (q • γ) := by rw [← hq]
          _ = (r * ↑uq⁻¹) * ((uq : H) * γ) := by rw [smul_eq_mul, huq]
          _ = r * ((↑uq⁻¹ * (uq : H)) * γ) := by simp only [mul_assoc]
          _ = r * γ := by simp
          _ = x := by rw [← smul_eq_mul, hr]
      have hn_coe : ((n : H) : ℍ[ℚ,-a,-b]) = ((n : ℚ) : ℍ[ℚ,-a,-b]) := by simp; rfl
      have hc_coe : (n : ℚ) • (c : ℍ[ℚ,-a,-b]) = (n : ℚ) • ρ := by
        have h1 := congrArg (fun z : H ↦ (z : ℍ[ℚ,-a,-b])) hc_mul
        simp only [Subalgebra.coe_mul, nH, x] at h1
        rw [hn_coe, ← QuaternionAlgebra.coe_commutes (n : ℚ),
          QuaternionAlgebra.coe_mul_eq_smul] at h1
        exact h1
      have hn_ne_rat : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hρ_eq : (c : ℍ[ℚ,-a,-b]) = ρ := by
        calc (c : ℍ[ℚ,-a,-b])
            = ((n : ℚ)⁻¹ * (n : ℚ)) • (c : ℍ[ℚ,-a,-b]) := by
                rw [inv_mul_cancel₀ hn_ne_rat, one_smul]
          _ = (n : ℚ)⁻¹ • ((n : ℚ) • (c : ℍ[ℚ,-a,-b])) := by rw [mul_smul]
          _ = (n : ℚ)⁻¹ • ((n : ℚ) • ρ) := by rw [hc_coe]
          _ = ((n : ℚ)⁻¹ * (n : ℚ)) • ρ := by rw [← mul_smul]
          _ = ρ := by rw [inv_mul_cancel₀ hn_ne_rat, one_smul]
      exact hρ (hρ_eq ▸ c.2)
    have hγ_coe : (γ : ℍ[ℚ,-a,-b]) =
        (n : ℚ) • ((v : ℍ[ℚ,-a,-b]) * ρ - ((-u : H) : ℍ[ℚ,-a,-b])) := by
      have h1 := congrArg (fun z : H ↦ (z : ℍ[ℚ,-a,-b])) huv
      simp only [smul_eq_mul, Subalgebra.coe_add, Subalgebra.coe_mul, x, nH] at h1
      have hn_coe : ((n : H) : ℍ[ℚ,-a,-b]) = ((n : ℚ) : ℍ[ℚ,-a,-b]) := by simp; rfl
      rw [hn_coe] at h1
      have hcomm_v : (v : ℍ[ℚ,-a,-b]) * ((n : ℚ) • ρ) =
          (n : ℚ) • ((v : ℍ[ℚ,-a,-b]) * ρ) := by
        rw [← QuaternionAlgebra.coe_mul_eq_smul, ← QuaternionAlgebra.coe_mul_eq_smul,
          ← mul_assoc, ← QuaternionAlgebra.coe_commutes (n : ℚ), mul_assoc]
      have hcomm_u : (u : ℍ[ℚ,-a,-b]) * ((n : ℚ) : ℍ[ℚ,-a,-b]) =
          (n : ℚ) • (u : ℍ[ℚ,-a,-b]) := by
        rw [← QuaternionAlgebra.coe_commutes (n : ℚ), QuaternionAlgebra.coe_mul_eq_smul]
      rw [hcomm_v, hcomm_u, add_comm, ← sub_neg_eq_add, ← smul_neg, ← smul_sub,
        ← NegMemClass.coe_neg] at h1
      exact h1.symm
    have hnorm_rel : (natNorm hH γ : ℚ) =
        (n : ℚ) ^ 2 * qNorm ((v : ℍ[ℚ,-a,-b]) * ρ - ((-u : H) : ℍ[ℚ,-a,-b])) := by
      rw [ratCast_natNorm ha hb hH, hγ_coe, qNorm_smul]
    have hn_sq_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    have hγ_pos_rat : (0 : ℚ) < (natNorm hH γ : ℚ) := by exact_mod_cast hγ_pos
    have hγ_lt_rat : (natNorm hH γ : ℚ) < (n : ℚ) ^ 2 := by exact_mod_cast hγ_lt
    refine ⟨v, -u, ?_, ?_⟩ <;> nlinarith
  · intro hDH
    classical
    refine ⟨fun I ↦ ?_⟩
    by_cases hI : I = ⊥
    · exact ⟨0, by simp [hI]⟩
    · have hex_elem : ∃ x ∈ I, x ≠ 0 := by
        by_contra h
        push Not at h
        apply hI
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨fun hx ↦ h x hx, fun hx ↦ hx ▸ I.zero_mem⟩
      obtain ⟨x₀, hx₀I, hx₀_ne⟩ := hex_elem
      let P : ℕ → Prop := fun k ↦ ∃ x ∈ I, x ≠ 0 ∧ natNorm hH x = k
      have hex : ∃ k, P k := ⟨natNorm hH x₀, x₀, hx₀I, hx₀_ne, rfl⟩
      obtain ⟨γ, hγI, hγ_ne, hγ_norm⟩ := Nat.find_spec hex
      have hmin : ∀ y ∈ I, y ≠ 0 → natNorm hH γ ≤ natNorm hH y := by
        intro y hyI hy_ne
        rw [hγ_norm]
        exact Nat.find_min' hex ⟨y, hyI, hy_ne, rfl⟩
      refine ⟨γ, ?_⟩
      have hspan_le : Submodule.span H {γ} ≤ I :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hγI)
      refine le_antisymm ?_ hspan_le
      intro δ hδI
      by_contra hδ_not_mem
      let _ := divisionRingOfPos ha hb
      let ρ : ℍ[ℚ,-a,-b] := (δ : ℍ[ℚ,-a,-b]) * (γ : ℍ[ℚ,-a,-b])⁻¹
      have hγ_coe_ne : (γ : ℍ[ℚ,-a,-b]) ≠ 0 := Subtype.coe_ne_coe.mpr hγ_ne
      have hρ_not_mem : ρ ∉ H := by
        intro hρH
        let c : H := ⟨ρ, hρH⟩
        have hcγ : c * γ = δ := by
          apply Subtype.ext
          simp only [Subalgebra.coe_mul, c, ρ, mul_assoc, inv_mul_cancel₀ hγ_coe_ne, mul_one]
        exact hδ_not_mem (Submodule.mem_span_singleton.mpr ⟨c, by rw [smul_eq_mul, hcγ]⟩)
      obtain ⟨α, β, hpos, hlt⟩ := hDH ρ hρ_not_mem
      let η : H := α * δ - β * γ
      have hηI : η ∈ I := by
        have h1 : α * δ ∈ I := by
          rw [← smul_eq_mul]
          exact I.smul_mem α hδI
        have h2 : β * γ ∈ I := by
          rw [← smul_eq_mul]
          exact I.smul_mem β hγI
        exact I.sub_mem h1 h2
      have hη_coe : (η : ℍ[ℚ,-a,-b]) =
          ((α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b])) * (γ : ℍ[ℚ,-a,-b]) := by
        simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, η, ρ, sub_mul, mul_assoc,
          inv_mul_cancel₀ hγ_coe_ne, mul_one]
      have hnorm_η : (natNorm hH η : ℚ) =
          qNorm ((α : ℍ[ℚ,-a,-b]) * ρ - (β : ℍ[ℚ,-a,-b])) * (natNorm hH γ : ℚ) := by
        rw [ratCast_natNorm ha hb hH, hη_coe, qNorm_mul, ratCast_natNorm ha hb hH]
      have hγ_norm_pos : (0 : ℚ) < (natNorm hH γ : ℚ) := by
        exact_mod_cast natNorm_pos_of_ne_zero ha hb hH hγ_ne
      have hη_norm_pos : 0 < natNorm hH η := by
        have : (0 : ℚ) < (natNorm hH η : ℚ) := by
          rw [hnorm_η]
          exact mul_pos hpos hγ_norm_pos
        exact_mod_cast this
      have hη_ne : η ≠ 0 := (natNorm_eq_zero_iff ha hb hH).not.mp (Nat.ne_of_gt hη_norm_pos)
      have hη_lt : natNorm hH η < natNorm hH γ := by
        have : (natNorm hH η : ℚ) < (natNorm hH γ : ℚ) := by
          rw [hnorm_η]
          nlinarith
        exact_mod_cast this
      exact Nat.not_lt_of_ge (hmin η hηI hη_ne) hη_lt

/-- **Right-PID Dedekind-Hasse criterion**: for `a, b > 0`, a `ℤ`-order `H` in `ℍ[ℚ,-a,-b]` is a
right principal ideal ring (`IsPrincipalIdealRing Hᵐᵒᵖ`) if and only if `IsRightDedekindHasse H`. -/
theorem isPrincipalIdealRing_mulOpposite_iff_isRightDedekindHasse (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) :
    IsPrincipalIdealRing Hᵐᵒᵖ ↔ IsRightDedekindHasse H :=
  (isPrincipalIdealRing_iff_mulOpposite hH).symm.trans
    ((isPrincipalIdealRing_iff_isLeftDedekindHasse ha hb hH).trans
      (isLeftDedekindHasse_iff_isRightDedekindHasse hH))

end PIDCriterion

section NormEuclidean

variable {a b : ℚ}

/-- Norm-Euclidean property for a `ℤ`-subalgebra `H` in `ℍ[ℚ,-a,-b]`: every `ρ : ℍ[ℚ,-a,-b]`
can be approximated within reduced norm `< 1` by some `β : H`. -/
def IsNormEuclidean (H : Subalgebra ℤ ℍ[ℚ,-a,-b]) : Prop :=
  ∀ ρ : ℍ[ℚ,-a,-b], ∃ β : H, qNorm (ρ - (β : ℍ[ℚ,-a,-b])) < 1

/-- Definitional formula for `IsNormEuclidean`. -/
lemma isNormEuclidean_def (H : Subalgebra ℤ ℍ[ℚ,-a,-b]) :
    IsNormEuclidean H = ∀ ρ : ℍ[ℚ,-a,-b], ∃ β : H, qNorm (ρ - (β : ℍ[ℚ,-a,-b])) < 1 :=
  rfl

/-- Unfolding characterization of `IsNormEuclidean`. -/
@[simp, grind =]
theorem isNormEuclidean_iff {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} :
    IsNormEuclidean H ↔ ∀ ρ : ℍ[ℚ,-a,-b], ∃ β : H, qNorm (ρ - (β : ℍ[ℚ,-a,-b])) < 1 :=
  Iff.rfl

/-- Every norm-Euclidean `ℤ`-subalgebra in `ℍ[ℚ,-a,-b]` (`a, b > 0`) satisfies the left
Dedekind-Hasse criterion (taking `α = 1`). -/
theorem IsNormEuclidean.isLeftDedekindHasse (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hEuc : IsNormEuclidean H) :
    IsLeftDedekindHasse H := by
  intro ρ hρ
  obtain ⟨β, hlt⟩ := hEuc ρ
  refine ⟨1, β, ?_, ?_⟩
  · simp only [OneMemClass.coe_one, one_mul]
    have hne : ρ - (β : ℍ[ℚ,-a,-b]) ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      exact hρ (h0 ▸ β.2)
    exact qNorm_pos_of_ne_zero ha hb hne
  · simpa only [OneMemClass.coe_one, one_mul] using hlt

/-- Every norm-Euclidean `ℤ`-order in `ℍ[ℚ,-a,-b]` (`a, b > 0`) satisfies the right
Dedekind-Hasse criterion. -/
theorem IsNormEuclidean.isRightDedekindHasse (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (hEuc : IsNormEuclidean H) :
    IsRightDedekindHasse H :=
  (isLeftDedekindHasse_iff_isRightDedekindHasse hH).mp (hEuc.isLeftDedekindHasse ha hb)

/-- Every norm-Euclidean `ℤ`-order in `ℍ[ℚ,-a,-b]` (`a, b > 0`) is a left principal ideal
ring. -/
theorem IsNormEuclidean.isPrincipalIdealRing (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (hEuc : IsNormEuclidean H) :
    IsPrincipalIdealRing H :=
  (isPrincipalIdealRing_iff_isLeftDedekindHasse ha hb hH).mpr (hEuc.isLeftDedekindHasse ha hb)

/-- Every norm-Euclidean `ℤ`-order in `ℍ[ℚ,-a,-b]` (`a, b > 0`) is a right principal ideal
ring. -/
theorem IsNormEuclidean.isPrincipalIdealRing_mulOpposite (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (hEuc : IsNormEuclidean H) :
    IsPrincipalIdealRing Hᵐᵒᵖ :=
  (isPrincipalIdealRing_iff_mulOpposite hH).mp (hEuc.isPrincipalIdealRing ha hb hH)

end NormEuclidean

section Maximality

variable {a b : ℚ}

/-- **Maximality of principal ideal orders**: if a `ℤ`-order `H` in `ℍ[ℚ,-a,-b]` (`a, b > 0`) is
a principal ideal ring, then `H` is a maximal `ℤ`-order in `ℍ[ℚ,-a,-b]`. -/
theorem isMaximalOrder_of_isPrincipalIdealRing (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (hPID : IsPrincipalIdealRing H) :
    IsMaximalOrder ℚ H := by
  have hDH : IsLeftDedekindHasse H :=
    (isPrincipalIdealRing_iff_isLeftDedekindHasse ha hb hH).mp hPID
  refine ⟨hH, fun L hL hHL ℓ hℓL ↦ ?_⟩
  by_contra hℓH
  obtain ⟨α, β, hpos, hlt⟩ := hDH ℓ hℓH
  have hmemL : (α : ℍ[ℚ,-a,-b]) * ℓ - (β : ℍ[ℚ,-a,-b]) ∈ L :=
    L.sub_mem (L.mul_mem (hHL α.2) hℓL) (hHL β.2)
  obtain ⟨z, hz⟩ := qNorm_mem_range_int hL hmemL
  rw [← hz] at hpos hlt
  have hz_pos : 0 < z := by exact_mod_cast hpos
  have hz_lt : z < 1 := by exact_mod_cast hlt
  omega

/-- Every right principal ideal `ℤ`-order in `ℍ[ℚ,-a,-b]` (`a, b > 0`) is a maximal `ℤ`-order. -/
theorem isMaximalOrder_of_isPrincipalIdealRing_mulOpposite (ha : 0 < a) (hb : 0 < b)
    {H : Subalgebra ℤ ℍ[ℚ,-a,-b]} (hH : IsOrder ℚ H) (hPID : IsPrincipalIdealRing Hᵐᵒᵖ) :
    IsMaximalOrder ℚ H :=
  isMaximalOrder_of_isPrincipalIdealRing ha hb hH
    ((isPrincipalIdealRing_iff_mulOpposite hH).mpr hPID)

end Maximality

end Papers.arxiv_2506_22651
