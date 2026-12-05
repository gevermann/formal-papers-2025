module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24546.Presentation

import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement

/-!
# Isomorphism Criterion for Split Metacyclic Presentations

This module formalizes the isomorphism criterion for split metacyclic $p$-group presentations
from Section 1 and Section 2 of Yuto Nogata, *"Non-isomorphic metacyclic $p$-groups of split type
with the same group zeta function"* (`arXiv:2512.24546`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_24546.GeneralSplitPresentation`: the general split presentation
  $G(\alpha, \beta, \gamma) = \langle a, b \mid a^\alpha = \id,\ b^\beta = \id,\
  b a b^{-1} = a^\gamma \rangle$ and its explicit identification `generalSplitMulEquiv` with
  `SplitMetacyclicGroup α β u hu`.
* `Papers.arxiv_2512_24546.splitMetacyclicGroup_primePow_mulEquiv_iff`: prime-power
  isomorphism criterion $M(p^m, p^n, u_1) \simeq M(p^m, p^n, u_2) \iff
  \langle u_1 \rangle = \langle u_2 \rangle$ inside $(\mathbb{Z}/p^m\mathbb{Z})^\times$.
* `Papers.arxiv_2512_24546.splitMetacyclicPresentation_mulEquiv_iff` and
  `Papers.arxiv_2512_24546.mainTheorem_part2`: **Corollary 2.4** (`cor:isom-Gpmn`) and
  **Theorem 1.1(II)** (`thm:metamaintheorem`), showing that for $k_1, k_2$ satisfying
  $k_i^{p^n} \equiv 1 \pmod{p^m}$,
  $$G(p, m, n, k_1) \simeq G(p, m, n, k_2) \iff
    \exists v \in (\mathbb{Z}/p^n\mathbb{Z})^\times,\ k_2 \equiv k_1^v \pmod{p^m}.$$

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 1, Theorem 1.1(II): `mainTheorem_part2`.
  * Section 2, Fact 2.3 (`\label{fac:split-meta-iso}`, citing Humphries and Skabelund 2015) and
    Corollary 2.4 (`\label{cor:isom-Gpmn}`, Eq. (2.2)):
    `splitMetacyclicGroup_primePow_mulEquiv_iff`, `splitMetacyclicPresentation_mulEquiv_iff`.

## Formalization Notes

Fact 2.3 (`fac:split-meta-iso`) omits the consistency condition
$\gamma_1^\beta \equiv \gamma_2^\beta \equiv 1 \pmod{\alpha}$; see `GeneralSplitIsomorphism.lean`
(`fact2_3_counterexample`, `generalSplit_mulEquiv_iff`) and `README.md#formalization-notes`.
In the prime-power setting of Corollary 2.4 here, validity is already assumed.
-/

@[expose] public section

open scoped commutatorElement

namespace Papers.arxiv_2512_24546

/-! ### 1. General Split Metacyclic Presentations and Fact 2.3 -/

/-- Defining relators $\{a^\alpha,\ b^\beta,\ b a b^{-1} a^{-\gamma}\}$ on two generators
`0` ($a$) and `1` ($b$) for arbitrary $\alpha, \beta \in \mathbb{N}$ and $\gamma \in \mathbb{Z}$. -/
def generalSplitRels (α β : ℕ) (γ : ℤ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ α, FreeGroup.of 1 ^ β,
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ (-γ)}

/-- Unfolding equation for `generalSplitRels`. -/
theorem generalSplitRels_def (α β : ℕ) (γ : ℤ) :
    generalSplitRels α β γ = {FreeGroup.of 0 ^ α, FreeGroup.of 1 ^ β,
      FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ (-γ)} := rfl

/-- The general split metacyclic presentation
$G(\alpha, \beta, \gamma) = \langle a, b \mid
a^\alpha = \id,\ b^\beta = \id,\ b a b^{-1} = a^\gamma \rangle$. -/
abbrev GeneralSplitPresentation (α β : ℕ) (γ : ℤ) : Type :=
  PresentedGroup (generalSplitRels α β γ)

/-- The first generator $a$ of `GeneralSplitPresentation α β γ`. -/
def generalSplitGenA (α β : ℕ) (γ : ℤ) : GeneralSplitPresentation α β γ :=
  PresentedGroup.of 0

/-- The second generator $b$ of `GeneralSplitPresentation α β γ`. -/
def generalSplitGenB (α β : ℕ) (γ : ℤ) : GeneralSplitPresentation α β γ :=
  PresentedGroup.of 1

/-- In `GeneralSplitPresentation α β γ`, $a^\alpha = 1$. -/
@[simp]
theorem generalSplitGenA_pow (α β : ℕ) (γ : ℤ) :
    (generalSplitGenA α β γ) ^ α = 1 := by
  have hmem : FreeGroup.of 0 ^ α ∈ generalSplitRels α β γ := by
    simp [generalSplitRels_def]
  have hmk : PresentedGroup.mk (rels := generalSplitRels α β γ)
      (FreeGroup.of 0 ^ α) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simpa [generalSplitGenA, PresentedGroup.of] using hmk

/-- In `GeneralSplitPresentation α β γ`, $b^\beta = 1$. -/
@[simp]
theorem generalSplitGenB_pow (α β : ℕ) (γ : ℤ) :
    (generalSplitGenB α β γ) ^ β = 1 := by
  have hmem : FreeGroup.of 1 ^ β ∈ generalSplitRels α β γ := by
    simp [generalSplitRels_def]
  have hmk : PresentedGroup.mk (rels := generalSplitRels α β γ)
      (FreeGroup.of 1 ^ β) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simpa [generalSplitGenB, PresentedGroup.of] using hmk

/-- In `GeneralSplitPresentation α β γ`, $b a b^{-1} = a^\gamma$. -/
@[simp]
theorem conj_generalSplitGenB_genA (α β : ℕ) (γ : ℤ) :
    generalSplitGenB α β γ * generalSplitGenA α β γ * (generalSplitGenB α β γ)⁻¹ =
      (generalSplitGenA α β γ) ^ γ := by
  have hmem : FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ (-γ) ∈
      generalSplitRels α β γ := by
    simp [generalSplitRels_def]
  have hmk : PresentedGroup.mk (rels := generalSplitRels α β γ)
      (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ (-γ)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simp only [map_mul, map_inv, map_zpow] at hmk
  change generalSplitGenB α β γ * generalSplitGenA α β γ *
    (generalSplitGenB α β γ)⁻¹ * (generalSplitGenA α β γ) ^ (-γ) = 1 at hmk
  rw [zpow_neg] at hmk
  exact mul_inv_eq_one.mp hmk

/-- The unit $u \in (\mathbb{Z}/\alpha\mathbb{Z})^\times$ determined by $\gamma \in \mathbb{Z}$
whenever $\beta \ge 1$ and $\gamma^\beta \equiv 1 \pmod{\alpha}$. -/
def generalSplitUnit {α β : ℕ} (hβ : 1 ≤ β) {γ : ℤ}
    (hγ : (γ : ZMod α) ^ β = 1) : (ZMod α)ˣ :=
  Units.ofPowEqOne (γ : ZMod α) β hγ (by omega)

/-- The underlying residue of `generalSplitUnit hβ hγ` in `ZMod α` is `(γ : ZMod α)`. -/
@[simp, grind =]
theorem val_generalSplitUnit {α β : ℕ} (hβ : 1 ≤ β) {γ : ℤ}
    (hγ : (γ : ZMod α) ^ β = 1) :
    ((generalSplitUnit hβ hγ : (ZMod α)ˣ) : ZMod α) = (γ : ZMod α) := rfl

/-- In $(\mathbb{Z}/\alpha\mathbb{Z})^\times$, `(generalSplitUnit hβ hγ) ^ β = 1`. -/
@[simp]
theorem generalSplitUnit_pow {α β : ℕ} (hβ : 1 ≤ β) {γ : ℤ}
    (hγ : (γ : ZMod α) ^ β = 1) :
    (generalSplitUnit hβ hγ) ^ β = 1 :=
  Units.ext hγ

/-- Explicit group isomorphism $G(\alpha, \beta, \gamma) \simeq* M(\alpha, \beta, u)$ whenever
$\alpha, \beta \ge 1$ and $\gamma^\beta \equiv 1 \pmod{\alpha}$. -/
noncomputable def generalSplitMulEquiv {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) {γ : ℤ}
    (hγ : (γ : ZMod α) ^ β = 1) :
    GeneralSplitPresentation α β γ ≃*
      SplitMetacyclicGroup α β (generalSplitUnit hβ hγ) (generalSplitUnit_pow hβ hγ) := by
  have : NeZero α := ⟨by omega⟩
  have : NeZero β := ⟨by omega⟩
  let u := generalSplitUnit hβ hγ
  have hu : u ^ β = 1 := generalSplitUnit_pow hβ hγ
  let aM := SplitMetacyclicGroup.a α β u hu
  let sN := SplitMetacyclicGroup.s α β u hu
  have haM_pow : aM ^ α = 1 := by
    change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod α))) ^ α = 1
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero, map_one]
  have hsN_pow : sN ^ β = 1 := by
    change (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod β))) ^ β = 1
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero, map_one]
  have hconj_M : sN * aM * sN⁻¹ = aM ^ γ := by
    have h1 := SplitMetacyclicGroup.conj_s_inl α β u hu 1
    rw [mul_one, val_generalSplitUnit] at h1
    change sN * aM * sN⁻¹ = aM ^ γ at *
    have haM_zpow : aM ^ γ = SemidirectProduct.inl (Multiplicative.ofAdd (γ : ZMod α)) := by
      simp only [aM, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inl.map_zpow, ← ofAdd_zsmul,
        zsmul_eq_mul, mul_one]
    rw [haM_zpow]
    exact h1
  let toHom : GeneralSplitPresentation α β γ →* SplitMetacyclicGroup α β u hu :=
    PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then aM else sN) (by
      intro r hr
      simp only [generalSplitRels_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [map_pow, FreeGroup.lift_apply_of, ↓reduceIte, haM_pow]
      · simp only [map_pow, FreeGroup.lift_apply_of]
        rw [ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ nomatch h), hsN_pow]
      · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ nomatch h), zpow_neg, hconj_M,
          mul_inv_cancel])
  have hconj_pres : generalSplitGenB α β γ * generalSplitGenA α β γ *
      (generalSplitGenB α β γ)⁻¹ =
      (generalSplitGenA α β γ) ^ (ZMod.cast (u : ZMod α) : ℤ) := by
    rw [conj_generalSplitGenB_genA]
    have hdvd : (α : ℤ) ∣ γ - (ZMod.cast (u : ZMod α) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [val_generalSplitUnit, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have heq : γ = (ZMod.cast (u : ZMod α) : ℤ) + (α : ℤ) * q := by linarith
    rw [heq, zpow_add, zpow_mul, zpow_natCast, generalSplitGenA_pow, one_zpow, mul_one]
  let invHom : SplitMetacyclicGroup α β u hu →* GeneralSplitPresentation α β γ :=
    splitMetacyclicLiftHom (by omega) hu (generalSplitGenA_pow α β γ)
      (generalSplitGenB_pow α β γ) hconj_pres
  have hto_a : toHom (generalSplitGenA α β γ) = aM := by
    change PresentedGroup.toGroup _ (PresentedGroup.of (0 : Fin 2)) = aM
    simp only [PresentedGroup.toGroup.of, ↓reduceIte]
  have hto_b : toHom (generalSplitGenB α β γ) = sN := by
    change PresentedGroup.toGroup _ (PresentedGroup.of (1 : Fin 2)) = sN
    simp only [PresentedGroup.toGroup.of]
    exact ite_eq_right_iff.mpr (fun (h : (1 : Fin 2) = 0) ↦ nomatch h)
  have hinv_a : invHom aM = generalSplitGenA α β γ :=
    splitMetacyclicLiftHom_a (by omega) hu (generalSplitGenA_pow α β γ)
      (generalSplitGenB_pow α β γ) hconj_pres
  have hinv_s : invHom sN = generalSplitGenB α β γ :=
    splitMetacyclicLiftHom_s (by omega) hu (generalSplitGenA_pow α β γ)
      (generalSplitGenB_pow α β γ) hconj_pres
  exact
    { toFun := toHom
      invFun := invHom
      left_inv := presentedGroup_hom_eq_id (invHom.comp toHom) fun i ↦ by
        fin_cases i
        · exact (congrArg invHom hto_a).trans hinv_a
        · exact (congrArg invHom hto_b).trans hinv_s
      right_inv := fun g ↦ by
        have hg : g = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right :=
          (SemidirectProduct.inl_left_mul_inr_right g).symm
        rw [hg, map_mul, map_mul]
        congr 1
        · obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g.left)
          have hgl : g.left = (Multiplicative.ofAdd (1 : ZMod α)) ^ z := by
            rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, hz, ofAdd_toAdd]
          have h1 : toHom (invHom (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod α)))) =
              SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod α)) :=
            (congrArg toHom hinv_a).trans hto_a
          rw [hgl, map_zpow, map_zpow, map_zpow, h1]
        · obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd g.right)
          have hgr : g.right = (Multiplicative.ofAdd (1 : ZMod β)) ^ z := by
            rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, hz, ofAdd_toAdd]
          have h2 : toHom (invHom (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod β)))) =
              SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod β)) :=
            (congrArg toHom hinv_s).trans hto_b
          rw [hgr, map_zpow, map_zpow, map_zpow, h2]
      map_mul' := toHom.map_mul }

private lemma zpow_eq_pow_natMod_add {G : Type*} [Group G] {g : G} {α : ℕ} [NeZero α]
    (hg : g ^ α = 1) (z : ℤ) : g ^ z = g ^ (z.natMod α + α) := by
  rw [pow_add, hg, mul_one]
  conv_lhs => rw [← Int.emod_add_mul_ediv z α, zpow_add, zpow_mul, zpow_natCast,
    hg, one_zpow, mul_one]
  have hnn : 0 ≤ z % (α : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr (NeZero.ne α))
  rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
  rfl

private lemma exists_coprime_exponent_of_zpowers_eq {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {u₁ u₂ : (ZMod α)ˣ} (hu₁ : u₁ ^ β = 1) (hzp : Subgroup.zpowers u₁ = Subgroup.zpowers u₂) :
    ∃ v : ℕ, Nat.Coprime v β ∧ u₁ ^ v = u₂ := by
  have : NeZero α := ⟨by omega⟩
  have : NeZero β := ⟨by omega⟩
  let d := orderOf u₁
  have hd_dvd_β : d ∣ β := orderOf_dvd_of_pow_eq_one hu₁
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_β (by omega)
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  obtain ⟨z₀, hz₀⟩ := Subgroup.mem_zpowers_iff.mp (hzp ▸ Subgroup.mem_zpowers u₂)
  let v₀ : ℕ := z₀.natMod d + d
  have hv₀_pow : u₁ ^ v₀ = u₂ := (zpow_eq_pow_natMod_add (pow_orderOf_eq_one u₁) z₀).symm.trans hz₀
  obtain ⟨w₀, hw₀⟩ := Subgroup.mem_zpowers_iff.mp (hzp.symm ▸ Subgroup.mem_zpowers u₁)
  let w₁ : ℕ := w₀.natMod d + d
  have hw₁_pow : u₂ ^ w₁ = u₁ := by
    have hd_u₂ : u₂ ^ d = 1 := by
      rw [← hv₀_pow, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    exact (zpow_eq_pow_natMod_add hd_u₂ w₀).symm.trans hw₀
  have hcop_v₀_d : Nat.Coprime v₀ d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd_one : Nat.gcd v₀ d ∣ 1 := by
      rcases Nat.eq_zero_or_pos (v₀ * w₁) with h0 | h1_le
      · have hpow1 : u₁ = 1 := by
          have : u₁ ^ (v₀ * w₁) = u₁ := by rw [pow_mul, hv₀_pow, hw₁_pow]
          rwa [h0, pow_zero, eq_comm] at this
        have hd1 : d = 1 := orderOf_eq_one_iff.mpr hpow1
        rw [hd1, Nat.gcd_one_right]
      · have hpow1 : u₁ ^ (v₀ * w₁) = u₁ ^ 1 := by rw [pow_mul, hv₀_pow, hw₁_pow, pow_one]
        have hdvd_vw : d ∣ v₀ * w₁ - 1 :=
          (Nat.modEq_iff_dvd' h1_le).mp (pow_eq_pow_iff_modEq.mp hpow1).symm
        have hg_vw : Nat.gcd v₀ d ∣ v₀ * w₁ := dvd_mul_of_dvd_left (Nat.gcd_dvd_left v₀ d) w₁
        have hg_sub : Nat.gcd v₀ d ∣ v₀ * w₁ - 1 := dvd_trans (Nat.gcd_dvd_right v₀ d) hdvd_vw
        exact (Nat.dvd_add_iff_right hg_sub).mpr (by rw [Nat.sub_add_cancel h1_le]; exact hg_vw)
    exact Nat.dvd_one.mp hdvd_one
  let t : ℕ := ∏ q ∈ β.primeFactors.filter (fun q ↦ ¬ q ∣ v₀), q
  refine ⟨v₀ + d * t, ?_, ?_⟩
  · refine Nat.coprime_of_dvd fun q hq hq_v hq_β ↦ ?_
    by_cases hqv₀ : q ∣ v₀
    · have hqd : ¬ q ∣ d := fun hqd ↦ hq.not_dvd_one (hcop_v₀_d ▸ Nat.dvd_gcd hqv₀ hqd)
      have hqt : ¬ q ∣ t := by
        refine hq.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun r hr ↦ ?_)
        simp only [Finset.mem_filter, Nat.mem_primeFactors] at hr
        exact hq.coprime_iff_not_dvd.mpr fun hqr ↦
          hr.2 ((Nat.prime_dvd_prime_iff_eq hq hr.1.1).mp hqr ▸ hqv₀)
      have hqdt : ¬ q ∣ d * t := hq.not_dvd_mul hqd hqt
      exact hqdt ((Nat.dvd_add_right hqv₀).mp hq_v)
    · have hmem : q ∈ β.primeFactors.filter (fun q ↦ ¬ q ∣ v₀) := by
        simp [Nat.mem_primeFactors, hq, hq_β, Nat.ne_of_gt (by omega : 0 < β), hqv₀]
      have hqt : q ∣ t := Finset.dvd_prod_of_mem _ hmem
      have hqdt : q ∣ d * t := dvd_mul_of_dvd_right hqt d
      exact hqv₀ ((Nat.dvd_add_left hqdt).mp hq_v)
  · rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one, hv₀_pow]

private noncomputable def mulEquivOfZpowersEq {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {u₁ u₂ : (ZMod α)ˣ} (hu₁ : u₁ ^ β = 1) {hu₂ : u₂ ^ β = 1}
    (hzp : Subgroup.zpowers u₁ = Subgroup.zpowers u₂) :
    SplitMetacyclicGroup α β u₂ hu₂ ≃* SplitMetacyclicGroup α β u₁ hu₁ := by
  have : NeZero α := ⟨by omega⟩
  have : NeZero β := ⟨by omega⟩
  have hex := exists_coprime_exponent_of_zpowers_eq hα hβ hu₁ hzp
  let v : ℕ := Classical.choose hex
  have hcop : Nat.Coprime v β := (Classical.choose_spec hex).1
  have hv : u₁ ^ v = u₂ := (Classical.choose_spec hex).2
  let uv : (ZMod β)ˣ := ZMod.unitOfCoprime v hcop
  have huv_val : ((uv : (ZMod β)ˣ) : ZMod β) = (v : ZMod β) := ZMod.coe_unitOfCoprime v hcop
  have hact : ∀ (y : ZMod β) (x : Multiplicative (ZMod α)),
      SplitMetacyclicGroup.action α β u₁ hu₁ (Multiplicative.ofAdd ((uv : ZMod β) * y)) x =
        SplitMetacyclicGroup.action α β u₂ hu₂ (Multiplicative.ofAdd y) x := by
    intro y x
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
    have hmul_cast : (uv : ZMod β) * (j : ZMod β) = (((v : ℤ) * j : ℤ) : ZMod β) := by
      rw [huv_val]; push_cast; rfl
    rw [hmul_cast, SplitMetacyclicGroup.action_ofAdd_intCast,
      SplitMetacyclicGroup.action_ofAdd_intCast]
    congr 2
    rw [zpow_mul, zpow_natCast, hv]
  exact
    { toFun := fun g ↦ ⟨g.left, Multiplicative.ofAdd ((uv : ZMod β) * Multiplicative.toAdd g.right)⟩
      invFun := fun g ↦
        ⟨g.left,
          Multiplicative.ofAdd (((uv⁻¹ : (ZMod β)ˣ) : ZMod β) * Multiplicative.toAdd g.right)⟩
      left_inv := fun g ↦ by
        apply SemidirectProduct.ext
        · rfl
        · apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            one_mul]
      right_inv := fun g ↦ by
        apply SemidirectProduct.ext
        · rfl
        · apply Multiplicative.toAdd.injective
          simp only [toAdd_ofAdd, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            one_mul]
      map_mul' := fun g₁ g₂ ↦ by
        apply SemidirectProduct.ext
        · simp only [SemidirectProduct.mul_left]
          rw [hact, ofAdd_toAdd]
        · apply Multiplicative.toAdd.injective
          simp only [SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd, mul_add] }

private lemma one_add_pow_of_sq_eq_zero' {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0)
    (j : ℕ) : (1 + x) ^ j = 1 + (j : R) * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    calc (1 + (j : R) * x) * (1 + x)
        = 1 + ((j : R) + 1) * x + (j : R) * x ^ 2 := by ring
      _ = 1 + ((j : R) + 1) * x := by rw [hx, mul_zero, add_zero]

private lemma splitMetacyclic_pow_nat_formula {α β : ℕ} {u : (ZMod α)ˣ} (hu : u ^ β = 1)
    (x₀ : ZMod α) (y₀ : ZMod β) (t : ℕ) :
    let w : ZMod α := ((u ^ (ZMod.cast y₀ : ℤ) : (ZMod α)ˣ) : ZMod α)
    (⟨Multiplicative.ofAdd x₀, Multiplicative.ofAdd y₀⟩ :
        SplitMetacyclicGroup α β u hu) ^ t =
      ⟨Multiplicative.ofAdd ((∑ j ∈ Finset.range t, w ^ j) * x₀),
        Multiplicative.ofAdd ((t : ZMod β) * y₀)⟩ := by
  intro w
  induction t with
  | zero =>
    rw [pow_zero]
    apply SemidirectProduct.ext <;> simp
  | succ t ih =>
    rw [pow_succ, ih]
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd ((∑ j ∈ Finset.range t, w ^ j) * x₀) *
          SplitMetacyclicGroup.action α β u hu (Multiplicative.ofAdd ((t : ZMod β) * y₀))
            (Multiplicative.ofAdd x₀) =
        Multiplicative.ofAdd ((∑ j ∈ Finset.range (t + 1), w ^ j) * x₀)
      have hact : ((u ^ (ZMod.cast ((t : ZMod β) * y₀) : ℤ) : (ZMod α)ˣ) : ZMod α) = w ^ t := by
        obtain ⟨k₀, rfl⟩ := ZMod.intCast_surjective y₀
        have hmul : ((t : ZMod β) * (k₀ : ZMod β)) = (((t : ℤ) * k₀ : ℤ) : ZMod β) := by
          push_cast; rfl
        have hpow : u ^ (ZMod.cast (((t : ℤ) * k₀ : ℤ) : ZMod β) : ℤ) =
            u ^ ((t : ℤ) * k₀) := by
          have hdvd : (β : ℤ) ∣
              (ZMod.cast (((t : ℤ) * k₀ : ℤ) : ZMod β) : ℤ) - (t : ℤ) * k₀ := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [sub_self]
          obtain ⟨q, hq⟩ := hdvd
          have heq : (ZMod.cast (((t : ℤ) * k₀ : ℤ) : ZMod β) : ℤ) =
              (t : ℤ) * k₀ + (β : ℤ) * q := by linarith
          rw [heq, zpow_add, zpow_mul u (β : ℤ) q, zpow_natCast, hu, one_zpow, mul_one]
        have hk₀ : u ^ (ZMod.cast (k₀ : ZMod β) : ℤ) = u ^ k₀ := by
          have hdvd : (β : ℤ) ∣ (ZMod.cast (k₀ : ZMod β) : ℤ) - k₀ := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [sub_self]
          obtain ⟨q, hq⟩ := hdvd
          have heq : (ZMod.cast (k₀ : ZMod β) : ℤ) = k₀ + (β : ℤ) * q := by linarith
          rw [heq, zpow_add, zpow_mul u (β : ℤ) q, zpow_natCast, hu, one_zpow, mul_one]
        rw [hmul, hpow]
        dsimp only [w]
        rw [hk₀, mul_comm (t : ℤ) k₀, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [SplitMetacyclicGroup.action_ofAdd, hact, ← ofAdd_add, Finset.sum_range_succ, add_mul]
    · apply Multiplicative.toAdd.injective
      simp only [SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd, Nat.cast_add, Nat.cast_one]
      ring

private lemma zmod_eq_of_mul_eq_of_sub_one_dvd {α d : ℕ} [NeZero α] (hd_α : d ∣ α)
    {x₀ u v : ZMod α} (hcop : Nat.Coprime x₀.val (α / d))
    (hmul : u * x₀ = v * x₀) (hdu : (d : ZMod α) ∣ u - 1) (hdv : (d : ZMod α) ∣ v - 1) :
    u = v := by
  have hα_pos : 0 < α := NeZero.pos α
  have hzero : (u - v) * x₀ = 0 := by linear_combination hmul
  have hdvd_mul : α ∣ (u - v).val * x₀.val := by
    have h1 : (((u - v).val * x₀.val : ℕ) : ZMod α) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hzero
    exact (ZMod.natCast_eq_zero_iff _ α).mp h1
  have hdvd_d : (d : ZMod α) ∣ u - v := by
    have heq : u - v = (u - 1) - (v - 1) := by ring
    rw [heq]
    exact dvd_sub hdu hdv
  obtain ⟨c, hc⟩ := hdvd_d
  have hdvd_d_val : d ∣ (u - v).val := by
    have h1 : (((d * c.val : ℕ) : ZMod α)) = u - v := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hc.symm
    by_cases hle : (u - v).val ≤ d * c.val
    · have hcast : (((d * c.val - (u - v).val : ℕ) : ZMod α)) = 0 := by
        rw [Nat.cast_sub hle, h1, ZMod.natCast_zmod_val, sub_self]
      have hα_dvd : α ∣ d * c.val - (u - v).val := (ZMod.natCast_eq_zero_iff _ α).mp hcast
      exact (Nat.dvd_sub_iff_right hle (dvd_mul_right d c.val)).mp (dvd_trans hd_α hα_dvd)
    · have hlt : d * c.val ≤ (u - v).val := by omega
      have hcast : ((((u - v).val - d * c.val : ℕ) : ZMod α)) = 0 := by
        rw [Nat.cast_sub hlt, h1, ZMod.natCast_zmod_val, sub_self]
      have hα_dvd : α ∣ (u - v).val - d * c.val := (ZMod.natCast_eq_zero_iff _ α).mp hcast
      have hd_sub : d ∣ (u - v).val - d * c.val := dvd_trans hd_α hα_dvd
      have hadd := dvd_add hd_sub (dvd_mul_right d c.val)
      rwa [Nat.sub_add_cancel hlt] at hadd
  have hdvd_α : α ∣ (u - v).val := by
    rcases eq_or_ne (u - v).val 0 with h0 | hne0
    · rw [h0]; exact dvd_zero α
    rw [← Nat.factorization_prime_le_iff_dvd (Nat.ne_of_gt hα_pos) hne0]
    intro p hp
    by_cases hp_αd : p ∣ α / d
    · have hpx : Nat.Coprime (p ^ α.factorization p) x₀.val :=
        (hp.coprime_iff_not_dvd.mpr fun hpx ↦
          hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpx hp_αd)).pow_left _
      have hp_α : p ^ α.factorization p ∣ α := Nat.ordProj_dvd α p
      have hp_uv : p ^ α.factorization p ∣ (u - v).val :=
        hpx.dvd_of_dvd_mul_right (dvd_trans hp_α hdvd_mul)
      exact (hp.pow_dvd_iff_le_factorization hne0).mp hp_uv
    · have hp_d : p ^ α.factorization p ∣ d := by
        have hp_α : p ^ α.factorization p ∣ d * (α / d) := by
          rw [Nat.mul_div_cancel' hd_α]; exact Nat.ordProj_dvd α p
        have hcop_p : Nat.Coprime (p ^ α.factorization p) (α / d) :=
          (hp.coprime_iff_not_dvd.mpr hp_αd).pow_left _
        exact hcop_p.dvd_of_dvd_mul_right hp_α
      exact (hp.pow_dvd_iff_le_factorization hne0).mp (dvd_trans hp_d hdvd_d_val)
  have hzero_uv : u - v = 0 := by
    rw [← ZMod.natCast_zmod_val (u - v)]
    exact (ZMod.natCast_eq_zero_iff _ α).mpr hdvd_α
  exact sub_eq_zero.mp hzero_uv

private lemma zmod_two_pow_one_add_two_mul_pow_two_pow {m r : ℕ} (hr : 1 ≤ r) (qb : ℕ) :
    ((2 ^ (r + 2) : ℕ) : ZMod (2 ^ m)) ∣
      ((1 + 2 * (qb : ZMod (2 ^ m))) ^ (2 ^ r) - 1) := by
  induction r, hr using Nat.le_induction with
  | base =>
    have heven : 2 ∣ qb * (qb + 1) := by
      rcases Nat.even_or_odd qb with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    obtain ⟨tq, htq⟩ := heven
    refine ⟨(tq : ZMod (2 ^ m)), ?_⟩
    have hcast : ((2 ^ (1 + 2) * tq : ℕ) : ZMod (2 ^ m)) =
        (4 : ZMod (2 ^ m)) * ((qb : ZMod (2 ^ m)) * ((qb : ZMod (2 ^ m)) + 1)) := by
      have hnat : 2 ^ (1 + 2) * tq = 4 * (qb * (qb + 1)) := by rw [htq]; ring
      rw [hnat]; push_cast; ring
    rw [← Nat.cast_mul, hcast]
    norm_num
    ring
  | succ r hr ih =>
    obtain ⟨k, hk⟩ := ih
    have hsplit : 2 ^ (2 * r + 4) = 2 ^ (r + 1 + 2) * 2 ^ (r + 1) := by
      rw [← pow_add]; congr 1; omega
    refine ⟨k + ((2 ^ (r + 1) : ℕ) : ZMod (2 ^ m)) * k ^ 2, ?_⟩
    have hpow_r : (1 + 2 * (qb : ZMod (2 ^ m))) ^ (2 ^ r) =
        1 + ((2 ^ (r + 2) : ℕ) : ZMod (2 ^ m)) * k := by
      linear_combination hk
    have h1 : ((2 ^ (r + 1 + 2) : ℕ) : ZMod (2 ^ m)) * k =
        2 * (((2 ^ (r + 2) : ℕ) : ZMod (2 ^ m)) * k) := by
      have hp : 2 ^ (r + 1 + 2) = 2 * 2 ^ (r + 2) := by
        rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ']
      rw [hp, Nat.cast_mul]; push_cast; ring
    have h2 : ((2 ^ (r + 1 + 2) : ℕ) : ZMod (2 ^ m)) *
        (((2 ^ (r + 1) : ℕ) : ZMod (2 ^ m)) * k ^ 2) =
        (((2 ^ (r + 2) : ℕ) : ZMod (2 ^ m)) * k) ^ 2 := by
      rw [← mul_assoc, ← Nat.cast_mul, ← hsplit,
        show 2 * r + 4 = (r + 2) * 2 by omega, pow_mul, Nat.cast_pow]
      ring
    conv_lhs => rw [pow_succ, pow_mul, hpow_r]
    rw [mul_add, h1, h2]
    ring

private lemma zmod_two_pow_one_add_mul_pow_two_pow {m c r : ℕ} (hc : 1 ≤ c) (hr : 1 ≤ r)
    (qb : ℕ) : ∃ y : ZMod (2 ^ m),
      ((1 + (qb : ZMod (2 ^ m)) * (2 ^ c : ZMod (2 ^ m))) ^ (2 ^ r)) =
        1 + (2 ^ r : ZMod (2 ^ m)) * ((qb : ZMod (2 ^ m)) * (2 ^ c : ZMod (2 ^ m))) + y ∧
        ((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) ∣ y := by
  set x : ZMod (2 ^ m) := (qb : ZMod (2 ^ m)) * (2 ^ c : ZMod (2 ^ m))
  have hx_div : ((2 ^ c : ℕ) : ZMod (2 ^ m)) ∣ x := ⟨(qb : ZMod (2 ^ m)), by
    dsimp only [x]; push_cast; ring⟩
  obtain ⟨kx, hkx⟩ := hx_div
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨x ^ 2, ?_, ?_⟩
    · rw [pow_one, pow_two]; ring
    · rw [hkx]
      refine ⟨kx ^ 2, ?_⟩
      have hpow : 2 ^ (2 * c + 1 - 1) = (2 ^ c) ^ 2 := by
        rw [show 2 * c + 1 - 1 = c * 2 by omega, pow_mul]
      rw [hpow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← pow_mul]; ring
  | succ r hr ih =>
    obtain ⟨y, hy_eq, ⟨ky, rfl⟩⟩ := ih
    refine ⟨(2 ^ (2 * r) : ZMod (2 ^ m)) * x ^ 2 +
        2 * (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) +
        (2 ^ (r + 1) : ZMod (2 ^ m)) * x *
          (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) +
        (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) ^ 2, ?_, ?_⟩
    · rw [pow_succ _ r, pow_mul, hy_eq]
      have h2r : (2 : ZMod (2 ^ m)) * (2 ^ r : ZMod (2 ^ m)) =
          (2 ^ (r + 1) : ZMod (2 ^ m)) := by rw [pow_succ']
      calc (1 + (2 ^ r : ZMod (2 ^ m)) * x +
              ((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) ^ 2
          = 1 + ((2 : ZMod (2 ^ m)) * (2 ^ r : ZMod (2 ^ m))) * x +
              ((2 ^ r : ZMod (2 ^ m)) ^ 2 * x ^ 2 +
                2 * (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) +
                ((2 : ZMod (2 ^ m)) * (2 ^ r : ZMod (2 ^ m))) * x *
                  (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) +
                (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) ^ 2) := by ring
        _ = _ := by rw [h2r, ← pow_mul, mul_comm r 2]
    · have hd1 : ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) ∣
          (2 ^ (2 * r) : ZMod (2 ^ m)) * x ^ 2 := by
        rw [hkx]
        have hsplit : 2 ^ (2 * c + 2 * r) = 2 ^ (2 * c + (r + 1) - 1) * 2 ^ r := by
          rw [← pow_add]; congr 1; omega
        refine ⟨((2 ^ r : ℕ) : ZMod (2 ^ m)) * kx ^ 2, ?_⟩
        have hcast : ((2 ^ (2 * c + 2 * r) : ℕ) : ZMod (2 ^ m)) =
            ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) *
              ((2 ^ r : ℕ) : ZMod (2 ^ m)) := by
          rw [← Nat.cast_mul, hsplit]
        calc (2 ^ (2 * r) : ZMod (2 ^ m)) * (((2 ^ c : ℕ) : ZMod (2 ^ m)) * kx) ^ 2
            = ((2 ^ (2 * c + 2 * r) : ℕ) : ZMod (2 ^ m)) * kx ^ 2 := by
                push_cast; rw [pow_add]; ring
          _ = ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) *
                (((2 ^ r : ℕ) : ZMod (2 ^ m)) * kx ^ 2) := by
                rw [hcast]; ring
      have hd2 : ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) ∣
          2 * (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) := by
        refine ⟨ky, ?_⟩
        have hpow : 2 ^ (2 * c + (r + 1) - 1) = 2 * 2 ^ (2 * c + r - 1) := by
          rw [show 2 * c + (r + 1) - 1 = (2 * c + r - 1) + 1 by omega, pow_succ']
        rw [hpow, Nat.cast_mul]; push_cast; ring
      have hd3 : ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) ∣
          (2 ^ (r + 1) : ZMod (2 ^ m)) * x *
            (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) := by
        obtain ⟨k3, hk3⟩ := hd2
        refine ⟨(2 ^ r : ZMod (2 ^ m)) * x * k3, ?_⟩
        have hpow : (2 ^ (r + 1) : ZMod (2 ^ m)) =
            (2 ^ r : ZMod (2 ^ m)) * (2 : ZMod (2 ^ m)) := by rw [pow_succ]
        calc (2 ^ (r + 1) : ZMod (2 ^ m)) * x *
                (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky)
            = (2 ^ r : ZMod (2 ^ m)) * x *
                (2 * (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky)) := by
                rw [hpow]; ring
          _ = ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) *
                ((2 ^ r : ZMod (2 ^ m)) * x * k3) := by rw [hk3]; ring
      have hd4 : ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) ∣
          (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) ^ 2 := by
        have hsplit : 2 ^ (2 * (2 * c + r - 1)) =
            2 ^ (2 * c + (r + 1) - 1) * 2 ^ (2 * c + r - 2) := by
          rw [← pow_add]; congr 1; omega
        refine ⟨((2 ^ (2 * c + r - 2) : ℕ) : ZMod (2 ^ m)) * ky ^ 2, ?_⟩
        have hcast : ((2 ^ (2 * (2 * c + r - 1)) : ℕ) : ZMod (2 ^ m)) =
            ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) *
              ((2 ^ (2 * c + r - 2) : ℕ) : ZMod (2 ^ m)) := by
          rw [← Nat.cast_mul, hsplit]
        calc (((2 ^ (2 * c + r - 1) : ℕ) : ZMod (2 ^ m)) * ky) ^ 2
            = ((2 ^ (2 * (2 * c + r - 1)) : ℕ) : ZMod (2 ^ m)) * ky ^ 2 := by
                rw [mul_pow, ← Nat.cast_pow, ← pow_mul, mul_comm (2 * c + r - 1) 2]
          _ = ((2 ^ (2 * c + (r + 1) - 1) : ℕ) : ZMod (2 ^ m)) *
                (((2 ^ (2 * c + r - 2) : ℕ) : ZMod (2 ^ m)) * ky ^ 2) := by
                rw [hcast]; ring
      exact dvd_add (dvd_add (dvd_add hd1 hd2) hd3) hd4

private lemma zpowers_le_of_mulEquiv_primePow {p m n : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (_hn : 1 ≤ n) {u₁ u₂ : (ZMod (p ^ m))ˣ}
    (hu₁ : u₁ ^ (p ^ n) = 1) (hu₂ : u₂ ^ (p ^ n) = 1)
    (Φ : SplitMetacyclicGroup (p ^ m) (p ^ n) u₁ hu₁ ≃*
      SplitMetacyclicGroup (p ^ m) (p ^ n) u₂ hu₂) :
    Subgroup.zpowers u₁ ≤ Subgroup.zpowers u₂ := by
  let α := p ^ m
  let β := p ^ n
  have hα : 1 ≤ α := Nat.one_le_pow m p hp.pos
  have hβ : 1 ≤ β := Nat.one_le_pow n p hp.pos
  have : NeZero α := ⟨by omega⟩
  have : NeZero β := ⟨by omega⟩
  let a₁ := SplitMetacyclicGroup.a α β u₁ hu₁
  let s₁ := SplitMetacyclicGroup.s α β u₁ hu₁
  let a₂ := SplitMetacyclicGroup.a α β u₂ hu₂
  let g₀ := Φ a₁
  let h₀ := Φ s₁
  have ha₁_ord : orderOf a₁ = α := by
    have h1 : a₁ = SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod α)) := rfl
    rw [h1, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
    exact ZMod.addOrderOf_one α
  have hg₀_ord : orderOf g₀ = α :=
    (orderOf_injective Φ.toMonoidHom Φ.injective a₁).trans ha₁_ord
  have hh₀_conj : h₀ * g₀ * h₀⁻¹ = g₀ ^ (ZMod.cast (u₁ : ZMod α) : ℤ) := by
    have h1 := SplitMetacyclicGroup.conj_s_inl α β u₁ hu₁ 1
    rw [mul_one] at h1
    have h1' : s₁ * a₁ * s₁⁻¹ = a₁ ^ (ZMod.cast (u₁ : ZMod α) : ℤ) := by
      refine h1.trans ?_
      simp only [a₁, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inl.map_zpow, ← ofAdd_zsmul,
        zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast]
    calc h₀ * g₀ * h₀⁻¹ = Φ (s₁ * a₁ * s₁⁻¹) := by simp [h₀, g₀]
      _ = Φ (a₁ ^ (ZMod.cast (u₁ : ZMod α) : ℤ)) := congrArg Φ h1'
      _ = g₀ ^ (ZMod.cast (u₁ : ZMod α) : ℤ) := map_zpow Φ a₁ _
  have ha₂_conj : ∃ rₐ : ℤ, a₂ * g₀ * a₂⁻¹ = g₀ ^ rₐ := by
    have hmem_base : Φ.symm a₂ * a₁ * (Φ.symm a₂)⁻¹ ∈
        SplitMetacyclicGroup.baseSubgroup α β u₁ hu₁ := by
      rw [SplitMetacyclicGroup.mem_baseSubgroup_iff, SemidirectProduct.mul_right,
        SemidirectProduct.mul_right, SemidirectProduct.inv_right]
      simp [a₁]
    rw [SplitMetacyclicGroup.baseSubgroup_eq_range_inl, MonoidHom.mem_range] at hmem_base
    obtain ⟨x, hx⟩ := hmem_base
    obtain ⟨rₐ, hrₐ⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    have hpow : a₁ ^ rₐ = Φ.symm a₂ * a₁ * (Φ.symm a₂)⁻¹ := by
      rw [← hx]
      simp only [a₁, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inl.map_zpow, ← ofAdd_zsmul,
        zsmul_eq_mul, mul_one, hrₐ, ofAdd_toAdd]
    refine ⟨rₐ, ?_⟩
    calc a₂ * g₀ * a₂⁻¹ = Φ (Φ.symm a₂ * a₁ * (Φ.symm a₂)⁻¹) := by simp [g₀]
      _ = Φ (a₁ ^ rₐ) := congrArg Φ hpow.symm
      _ = g₀ ^ rₐ := map_zpow Φ a₁ rₐ
  obtain ⟨rₐ, hrₐ⟩ := ha₂_conj
  let x₀ : ZMod α := Multiplicative.toAdd g₀.left
  let y₀ : ZMod β := Multiplicative.toAdd g₀.right
  let x₁ : ZMod α := Multiplicative.toAdd h₀.left
  let y₁ : ZMod β := Multiplicative.toAdd h₀.right
  have hg₀_eq : g₀ = ⟨Multiplicative.ofAdd x₀, Multiplicative.ofAdd y₀⟩ := by
    apply SemidirectProduct.ext <;> simp [x₀, y₀]
  have hh₀_eq : h₀ = ⟨Multiplicative.ofAdd x₁, Multiplicative.ofAdd y₁⟩ := by
    apply SemidirectProduct.ext <;> simp [x₁, y₁]
  let wUnit : (ZMod α)ˣ := u₂ ^ (ZMod.cast y₀ : ℤ)
  let uhUnit : (ZMod α)ˣ := u₂ ^ (ZMod.cast y₁ : ℤ)
  let w : ZMod α := (wUnit : ZMod α)
  let uh : ZMod α := (uhUnit : ZMod α)
  let d : ℕ := addOrderOf y₀
  have hg₀_pow_α : g₀ ^ α = 1 := hg₀_ord ▸ pow_orderOf_eq_one g₀
  have hd_dvd_α : d ∣ α := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    have hr := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.right)
      hg₀_pow_α
    have hpow := splitMetacyclic_pow_nat_formula hu₂ x₀ y₀ α
    rw [← hg₀_eq] at hpow
    rw [hpow] at hr
    simpa [nsmul_eq_mul] using hr
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_α (by omega)
  let S : ZMod α := ∑ j ∈ Finset.range d, w ^ j
  have hg₀_pow_d : g₀ ^ d = ⟨Multiplicative.ofAdd (S * x₀), 1⟩ := by
    have hpow := splitMetacyclic_pow_nat_formula hu₂ x₀ y₀ d
    rw [← hg₀_eq] at hpow
    rw [hpow]
    apply SemidirectProduct.ext
    · rfl
    · apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd, toAdd_one, ← nsmul_eq_mul]
      exact addOrderOf_nsmul_eq_zero y₀
  have hSx₀_gcd : Nat.gcd (S * x₀).val α = d := by
    have hord_gd : orderOf (g₀ ^ d) = α / d := by
      rw [orderOf_pow_of_dvd (Nat.ne_of_gt hd_pos) (hg₀_ord.symm ▸ hd_dvd_α), hg₀_ord]
    have hord_inl : orderOf (g₀ ^ d) = addOrderOf (S * x₀) := by
      have hinl : g₀ ^ d = SemidirectProduct.inl (Multiplicative.ofAdd (S * x₀)) := hg₀_pow_d
      rw [hinl, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
      rfl
    have hadd_ord : addOrderOf (S * x₀) = α / α.gcd (S * x₀).val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (S * x₀)]
      exact ZMod.addOrderOf_coe (S * x₀).val (NeZero.ne α)
    rw [hord_gd, hadd_ord] at hord_inl
    have hdiv_pos : 0 < α / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_α) hd_pos
    have hmul_eq : α.gcd (S * x₀).val * (α / d) = d * (α / d) := by
      calc α.gcd (S * x₀).val * (α / d)
          = α.gcd (S * x₀).val * (α / α.gcd (S * x₀).val) := by rw [hord_inl]
        _ = α := Nat.mul_div_cancel' (Nat.gcd_dvd_left α _)
        _ = d * (α / d) := (Nat.mul_div_cancel' hd_dvd_α).symm
    rw [Nat.gcd_comm]
    exact Nat.eq_of_mul_eq_mul_right hdiv_pos hmul_eq
  let nₐ : ℕ := rₐ.natMod α + α
  have hnₐ_pow : g₀ ^ rₐ = g₀ ^ nₐ := zpow_eq_pow_natMod_add hg₀_pow_α rₐ
  let nb : ℕ := (ZMod.cast (u₁ : ZMod α) : ℤ).natMod α + α
  have hnb_pow : g₀ ^ (ZMod.cast (u₁ : ZMod α) : ℤ) = g₀ ^ nb :=
    zpow_eq_pow_natMod_add hg₀_pow_α (ZMod.cast (u₁ : ZMod α) : ℤ)
  have hnb_cast : (nb : ZMod α) = (u₁ : ZMod α) := by
    dsimp only [nb]
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    let hs : ℤ := (ZMod.cast (u₁ : ZMod α) : ℤ)
    have hnn : 0 ≤ hs % (α : ℤ) := Int.emod_nonneg hs (Int.natCast_ne_zero.mpr (NeZero.ne α))
    have hmod : ((hs.natMod α : ℕ) : ZMod α) = (hs : ZMod α) := by
      have hcast : ((hs.natMod α : ℕ) : ℤ) = hs % (α : ℤ) := Int.toNat_of_nonneg hnn
      rw [← Int.cast_natCast, hcast, ZMod.intCast_mod]
    rw [hmod]
    exact ZMod.intCast_zmod_cast (u₁ : ZMod α)
  have hd_nₐ : d ∣ nₐ - 1 := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    have hr := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.right)
      (hrₐ.trans hnₐ_pow)
    have hpow := splitMetacyclic_pow_nat_formula hu₂ x₀ y₀ nₐ
    rw [← hg₀_eq] at hpow
    rw [hpow] at hr
    simp only [a₂, SplitMetacyclicGroup.a_def, hg₀_eq, SemidirectProduct.mul_right,
      SemidirectProduct.right_inl, SemidirectProduct.inv_right, one_mul, inv_one, mul_one,
      toAdd_ofAdd] at hr
    have hsub : ((nₐ - 1 : ℕ) : ZMod β) * y₀ = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ nₐ), Nat.cast_one]
      linear_combination hr.symm
    simpa [nsmul_eq_mul] using hsub
  have hd_nb : d ∣ nb - 1 := by
    refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    have hr := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.right)
      (hh₀_conj.trans hnb_pow)
    have hpow := splitMetacyclic_pow_nat_formula hu₂ x₀ y₀ nb
    rw [← hg₀_eq] at hpow
    rw [hpow] at hr
    simp only [hh₀_eq, hg₀_eq, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      toAdd_mul, toAdd_inv, toAdd_ofAdd] at hr
    have hsub : ((nb - 1 : ℕ) : ZMod β) * y₀ = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ nb), Nat.cast_one]
      linear_combination hr.symm
    simpa [nsmul_eq_mul] using hsub
  let qₐ : ℕ := (nₐ - 1) / d
  let qb : ℕ := (nb - 1) / d
  have hnₐ_eq : nₐ = 1 + qₐ * d := by
    have h1 : qₐ * d = nₐ - 1 := Nat.div_mul_cancel hd_nₐ
    have h2 : 1 ≤ nₐ := by dsimp only [nₐ]; omega
    omega
  have hnb_eq : nb = 1 + qb * d := by
    have h1 : qb * d = nb - 1 := Nat.div_mul_cancel hd_nb
    have h2 : 1 ≤ nb := by dsimp only [nb]; omega
    omega
  have h1_sub_w : 1 - w = (qₐ : ZMod α) * (S * x₀) := by
    have hl := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.left)
      (hrₐ.trans hnₐ_pow)
    rw [hnₐ_eq, add_comm 1, pow_add, pow_one, mul_comm qₐ d, pow_mul, hg₀_pow_d, hg₀_eq] at hl
    have hgd_q : (⟨Multiplicative.ofAdd (S * x₀), 1⟩ : SplitMetacyclicGroup α β u₂ hu₂) ^ qₐ =
        ⟨Multiplicative.ofAdd ((qₐ : ZMod α) * (S * x₀)), 1⟩ := by
      simpa [nsmul_eq_mul] using splitMetacyclic_pow_nat_formula hu₂ (S * x₀) 0 qₐ
    rw [hgd_q] at hl
    simp only [a₂, SplitMetacyclicGroup.a_def, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.inv_left, map_one, inv_one, MulAut.one_apply, map_inv, toAdd_mul,
      toAdd_inv, toAdd_ofAdd, toAdd_one, zero_add,
      SplitMetacyclicGroup.action_apply_toAdd] at hl
    have hw1 : ((u₂ ^ (ZMod.cast y₀ : ℤ) : (ZMod α)ˣ) : ZMod α) * 1 = w := mul_one w
    rw [hw1] at hl
    linear_combination hl
  have huh_x₀ : uh * x₀ + (1 - w) * x₁ = x₀ + (qb : ZMod α) * (S * x₀) := by
    have hl := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.left)
      (hh₀_conj.trans hnb_pow)
    rw [hnb_eq, add_comm 1, pow_add, pow_one, mul_comm qb d, pow_mul, hg₀_pow_d, hg₀_eq, hh₀_eq]
      at hl
    have hgd_q : (⟨Multiplicative.ofAdd (S * x₀), 1⟩ : SplitMetacyclicGroup α β u₂ hu₂) ^ qb =
        ⟨Multiplicative.ofAdd ((qb : ZMod α) * (S * x₀)), 1⟩ := by
      simpa [nsmul_eq_mul] using splitMetacyclic_pow_nat_formula hu₂ (S * x₀) 0 qb
    rw [hgd_q] at hl
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left,
      map_one, MulAut.one_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd,
      SplitMetacyclicGroup.action_apply_toAdd] at hl
    have hneg_act : ((u₂ ^ (ZMod.cast (y₁ + y₀) : ℤ) : (ZMod α)ˣ) : ZMod α) *
        ((u₂ ^ (ZMod.cast (-y₁) : ℤ) : (ZMod α)ˣ) : ZMod α) = w := by
      rw [← Units.val_mul, ← zpow_add]
      congr 1
      have hdvd : (β : ℤ) ∣
          ((ZMod.cast (y₁ + y₀) : ℤ) + (ZMod.cast (-y₁) : ℤ)) - (ZMod.cast y₀ : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        ring
      obtain ⟨q, hq⟩ := hdvd
      have heq : (ZMod.cast (y₁ + y₀) : ℤ) + (ZMod.cast (-y₁) : ℤ) =
          (ZMod.cast y₀ : ℤ) + (β : ℤ) * q := by linarith
      rw [heq, zpow_add, zpow_mul, zpow_natCast, hu₂, one_zpow, mul_one]
    rw [← mul_assoc, hneg_act] at hl
    linear_combination hl
  have hwS_zero : (w - 1) * S = 0 := by
    dsimp only [S]
    rw [mul_comm, geom_sum_mul]
    have hwd : w ^ d = 1 := by
      dsimp only [w]
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← Units.val_one]
      congr 1
      have hdvd : (β : ℤ) ∣ (ZMod.cast y₀ : ℤ) * (d : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [mul_comm, ← nsmul_eq_mul]
        exact addOrderOf_nsmul_eq_zero y₀
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, zpow_mul, zpow_natCast, hu₂, one_zpow]
    rw [hwd, sub_self]
  have hw_sq : (w - 1) ^ 2 = 0 := by
    calc (w - 1) ^ 2 = (w - 1) * (-(1 - w)) := by ring
      _ = (w - 1) * (-((qₐ : ZMod α) * (S * x₀))) := by rw [h1_sub_w]
      _ = -((qₐ : ZMod α) * x₀) * ((w - 1) * S) := by ring
      _ = 0 := by rw [hwS_zero, mul_zero]
  have hd_S : d ∣ S.val := by
    have hd_Sx₀ : d ∣ (S * x₀).val := by rw [← hSx₀_gcd]; exact Nat.gcd_dvd_left _ α
    obtain ⟨mSx, hmSx⟩ := hd_Sx₀
    have hSx₀_cast : S * x₀ = (d : ZMod α) * (mSx : ZMod α) := by
      rw [← ZMod.natCast_zmod_val (S * x₀), hmSx, Nat.cast_mul]
    have h1w_cast : 1 - w = (d : ZMod α) * ((qₐ : ZMod α) * (mSx : ZMod α)) := by
      rw [h1_sub_w, hSx₀_cast]; ring
    have hw_pow_d : ∀ j : ℕ, ∃ r : ZMod α, w ^ j = 1 + (d : ZMod α) * r := by
      intro j
      induction j with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        obtain ⟨r, hr⟩ := ih
        have hw1 : w = 1 - (1 - w) := by ring
        refine ⟨r - (qₐ : ZMod α) * (mSx : ZMod α) * (1 + (d : ZMod α) * r), ?_⟩
        rw [pow_succ, hr]
        conv_lhs => rhs; rw [hw1, h1w_cast]
        ring
    choose r hr using hw_pow_d
    have hS_cast : S = (d : ZMod α) * (1 + ∑ j ∈ Finset.range d, r j) := by
      dsimp only [S]
      simp_rw [hr]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum]
      ring
    let cS : ℕ := (1 + ∑ j ∈ Finset.range d, r j).val
    have hval : (d * cS) % α = S.val := by
      rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ← hS_cast]
    rw [← hval]
    exact (Nat.dvd_mod_iff hd_dvd_α).mpr (dvd_mul_right d cS)
  have hcop_x₀ : Nat.Coprime x₀.val (α / d) := by
    have hgcd_prod : Nat.gcd (S.val * x₀.val) α = d := by
      rw [Nat.gcd_comm, Nat.gcd_rec, ← ZMod.val_mul]
      exact hSx₀_gcd
    obtain ⟨s₀, hs₀⟩ := hd_S
    have hα_eq : α = d * (α / d) := (Nat.mul_div_cancel' hd_dvd_α).symm
    rw [hs₀, mul_assoc] at hgcd_prod
    conv_lhs at hgcd_prod => rhs; rw [hα_eq]
    rw [Nat.gcd_mul_left] at hgcd_prod
    have hcop_mul : Nat.Coprime (s₀ * x₀.val) (α / d) :=
      Nat.eq_of_mul_eq_mul_left hd_pos (hgcd_prod.trans (mul_one d).symm)
    exact Nat.Coprime.of_dvd_left (dvd_mul_left x₀.val s₀) hcop_mul
  -- Since M₁ / ⟨a₁⟩ is cyclic (hence abelian), [M₂, M₂] ≤ ⟨g₀⟩, so d ∣ (u₂ - 1).val
  have hd_u₂ : (d : ZMod α) ∣ (u₂ : ZMod α) - 1 := by
    have hcomm_le : commutator (SplitMetacyclicGroup α β u₂ hu₂) ≤ Subgroup.zpowers g₀ := by
      change ⁅(⊤ : Subgroup (SplitMetacyclicGroup α β u₂ hu₂)), ⊤⁆ ≤ Subgroup.zpowers g₀
      rw [Subgroup.commutator_le]
      intro x _ y _
      have hcomm1 : ⁅Φ.symm x, Φ.symm y⁆ ∈ Subgroup.zpowers a₁ := by
        have hright : (⁅Φ.symm x, Φ.symm y⁆).right = 1 := by
          simp only [commutatorElement_def, SemidirectProduct.mul_right,
            SemidirectProduct.inv_right]
          rw [mul_comm (Φ.symm x).right, mul_inv_cancel_right, mul_inv_cancel]
        obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd (⁅Φ.symm x, Φ.symm y⁆).left)
        refine ⟨k, SemidirectProduct.ext ?_ ?_⟩
        · simp only [a₁, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inl.map_zpow,
            ← ofAdd_zsmul, zsmul_eq_mul, mul_one, hk, SemidirectProduct.left_inl]
          rw [ofAdd_toAdd]
        · simp only [a₁, SplitMetacyclicGroup.a_def, ← SemidirectProduct.inl.map_zpow,
            SemidirectProduct.right_inl, hright]
      obtain ⟨k, hk⟩ := hcomm1
      refine ⟨k, ?_⟩
      calc g₀ ^ k = Φ (a₁ ^ k) := (map_zpow Φ a₁ k).symm
        _ = Φ ⁅Φ.symm x, Φ.symm y⁆ := congrArg Φ hk
        _ = ⁅Φ (Φ.symm x), Φ (Φ.symm y)⁆ := map_commutatorElement Φ (Φ.symm x) (Φ.symm y)
        _ = ⁅x, y⁆ := by simp
    have hu₂_mem : SemidirectProduct.inl (φ := SplitMetacyclicGroup.action α β u₂ hu₂)
        (Multiplicative.ofAdd ((u₂ : ZMod α) - 1)) ∈ Subgroup.zpowers g₀ := by
      apply hcomm_le
      rw [SplitMetacyclicGroup.commutator_eq_zpowers]
      exact Subgroup.mem_zpowers _
    obtain ⟨mz, hmz⟩ := hu₂_mem
    let m' : ℕ := mz.natMod α + α
    have hm' : g₀ ^ m' = SemidirectProduct.inl (Multiplicative.ofAdd ((u₂ : ZMod α) - 1)) :=
      (zpow_eq_pow_natMod_add hg₀_pow_α mz).symm.trans hmz
    have hd_m' : d ∣ m' := by
      refine addOrderOf_dvd_of_nsmul_eq_zero ?_
      have hr := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.right)
        hm'
      have hpow := splitMetacyclic_pow_nat_formula hu₂ x₀ y₀ m'
      rw [← hg₀_eq] at hpow
      rw [hpow] at hr
      simp only [SemidirectProduct.right_inl, toAdd_one, toAdd_ofAdd] at hr
      simpa [nsmul_eq_mul] using hr
    obtain ⟨qm, hqm⟩ := hd_m'
    rw [hqm, pow_mul, hg₀_pow_d] at hm'
    have hgd_qm : (⟨Multiplicative.ofAdd (S * x₀), 1⟩ : SplitMetacyclicGroup α β u₂ hu₂) ^ qm =
        ⟨Multiplicative.ofAdd ((qm : ZMod α) * (S * x₀)), 1⟩ := by
      simpa [nsmul_eq_mul] using splitMetacyclic_pow_nat_formula hu₂ (S * x₀) 0 qm
    rw [hgd_qm] at hm'
    have hl := congrArg (fun z : SplitMetacyclicGroup α β u₂ hu₂ ↦ Multiplicative.toAdd z.left) hm'
    simp only [SemidirectProduct.left_inl, toAdd_ofAdd] at hl
    obtain ⟨s₀, hs₀⟩ := hd_S
    have hS_div : (d : ZMod α) ∣ S := ⟨(s₀ : ZMod α), by
      rw [← ZMod.natCast_zmod_val S, hs₀, Nat.cast_mul]⟩
    rw [← hl]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hS_div x₀) _
  -- Deduce (nₐ : ZMod α) = 2 - w = (wUnit⁻¹ : ZMod α) and (nb : ZMod α) = uh * (wUnit⁻¹)^t_exp
  obtain ⟨s₀, hs₀⟩ := hd_S
  have hS_div : (d : ZMod α) ∣ S := ⟨(s₀ : ZMod α), by
    rw [← ZMod.natCast_zmod_val S, hs₀, Nat.cast_mul]⟩
  -- Show (d : ZMod α) * (w - 1) = 0 from (w - 1) * S = 0 and Nat.gcd S.val α ∣ d
  have hd_w_zero : (d : ZMod α) * (w - 1) = 0 := by
    have hdvd_wS : α ∣ (w - 1).val * S.val := by
      have h1 : (((w - 1).val * S.val : ℕ) : ZMod α) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hwS_zero
      exact (ZMod.natCast_eq_zero_iff _ α).mp h1
    have hcop_s₀ : Nat.Coprime s₀ (α / d) := by
      have hgcd_prod : Nat.gcd (d * (s₀ * x₀.val)) (d * (α / d)) = d := by
        rw [← mul_assoc, ← hs₀, Nat.mul_div_cancel' hd_dvd_α,
          Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm, ← ZMod.val_mul, Nat.gcd_comm]
        exact hSx₀_gcd
      rw [Nat.gcd_mul_left] at hgcd_prod
      have hcop_mul : Nat.Coprime (s₀ * x₀.val) (α / d) :=
        Nat.eq_of_mul_eq_mul_left hd_pos (hgcd_prod.trans (mul_one d).symm)
      exact Nat.Coprime.of_dvd_left (dvd_mul_right s₀ x₀.val) hcop_mul
    have hdvd_αd : (α / d) ∣ (w - 1).val := by
      have hdvd_wS' : d * (α / d) ∣ d * ((w - 1).val * s₀) := by
        rw [Nat.mul_div_cancel' hd_dvd_α, ← mul_assoc, mul_comm d (w - 1).val, mul_assoc, ← hs₀]
        exact hdvd_wS
      have h1 : (α / d) ∣ (w - 1).val * s₀ :=
        Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd_wS'
      exact hcop_s₀.symm.dvd_of_dvd_mul_right h1
    obtain ⟨cw, hcw⟩ := hdvd_αd
    have hw_cast : w - 1 = ((α / d : ℕ) : ZMod α) * (cw : ZMod α) := by
      rw [← ZMod.natCast_zmod_val (w - 1), hcw, Nat.cast_mul]
    rw [hw_cast, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd_α,
      ZMod.natCast_self, zero_mul]
  -- Linear expansion S = d + (∑ j < d, j) * (w - 1) and 2 * (S - d) = 0
  have hS_lin : S = (d : ZMod α) + (∑ j ∈ Finset.range d, (j : ZMod α)) * (w - 1) := by
    have h1 : S = ∑ j ∈ Finset.range d, (1 + (j : ZMod α) * (w - 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hw1 : w = 1 + (w - 1) := by ring
      conv_lhs => rw [hw1]
      rw [one_add_pow_of_sq_eq_zero' hw_sq]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.sum_mul]
  have htwo_Sd : (2 : ZMod α) * (S - (d : ZMod α)) = 0 := by
    have hsum2 : (2 : ZMod α) * ∑ j ∈ Finset.range d, (j : ZMod α) =
        (d : ZMod α) * ((d : ZMod α) - 1) := by
      have hnat := Finset.sum_range_id_mul_two d
      have hcast := congrArg (fun n : ℕ ↦ (n : ZMod α)) hnat
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hcast
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hcast
      linear_combination hcast
    calc (2 : ZMod α) * (S - (d : ZMod α))
        = ((2 : ZMod α) * ∑ j ∈ Finset.range d, (j : ZMod α)) * (w - 1) := by
            rw [hS_lin]; ring
      _ = ((d : ZMod α) * ((d : ZMod α) - 1)) * (w - 1) := by rw [hsum2]
      _ = ((d : ZMod α) - 1) * ((d : ZMod α) * (w - 1)) := by ring
      _ = 0 := by rw [hd_w_zero, mul_zero]
  -- Unit right-hand side: uhUnit * wUnit⁻¹ ^ t_exp ∈ Subgroup.zpowers u₂
  let t_exp : ℕ := (Nat.gcdA x₀.val (α / d) * (x₁.val : ℤ)).natMod α
  have ht_exp_cast : (t_exp : ZMod α) = (Nat.gcdA x₀.val (α / d) : ZMod α) * x₁ := by
    dsimp only [t_exp]
    let zt : ℤ := Nat.gcdA x₀.val (α / d) * (x₁.val : ℤ)
    have hnn : 0 ≤ zt % (α : ℤ) := Int.emod_nonneg zt (Int.natCast_ne_zero.mpr (NeZero.ne α))
    have hcast : ((zt.natMod α : ℕ) : ℤ) = zt % (α : ℤ) := Int.toNat_of_nonneg hnn
    rw [← Int.cast_natCast, hcast, ZMod.intCast_mod]
    dsimp only [zt]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hd_x₀_inv : (d : ZMod α) * x₀ * (Nat.gcdA x₀.val (α / d) : ZMod α) = (d : ZMod α) := by
    have hbez_x : (1 : ℤ) = (x₀.val : ℤ) * Nat.gcdA x₀.val (α / d) +
        ((α / d : ℕ) : ℤ) * Nat.gcdB x₀.val (α / d) := by
      have h := Nat.gcd_eq_gcd_ab x₀.val (α / d)
      rwa [hcop_x₀.gcd_eq_one, Nat.cast_one] at h
    have hmul_d : (d : ℤ) = (d : ℤ) * (x₀.val : ℤ) * Nat.gcdA x₀.val (α / d) +
        (α : ℤ) * Nat.gcdB x₀.val (α / d) := by
      have hαd : (d : ℤ) * ((α / d : ℕ) : ℤ) = (α : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hd_dvd_α
      calc (d : ℤ) = (d : ℤ) * 1 := (mul_one _).symm
        _ = (d : ℤ) * ((x₀.val : ℤ) * Nat.gcdA x₀.val (α / d) +
              ((α / d : ℕ) : ℤ) * Nat.gcdB x₀.val (α / d)) := by rw [← hbez_x]
        _ = (d : ℤ) * (x₀.val : ℤ) * Nat.gcdA x₀.val (α / d) +
              ((d : ℤ) * ((α / d : ℕ) : ℤ)) * Nat.gcdB x₀.val (α / d) := by ring
        _ = (d : ℤ) * (x₀.val : ℤ) * Nat.gcdA x₀.val (α / d) +
              (α : ℤ) * Nat.gcdB x₀.val (α / d) := by rw [hαd]
    have hcast := congrArg (fun z : ℤ ↦ (z : ZMod α)) hmul_d
    push_cast at hcast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast.symm
  let rhsUnit : (ZMod α)ˣ := uhUnit * wUnit⁻¹ ^ t_exp
  have hrhsUnit_mem : rhsUnit ∈ Subgroup.zpowers u₂ := by
    refine Subgroup.mul_mem _ (Subgroup.zpow_mem_zpowers u₂ _) ?_
    exact Subgroup.pow_mem _ (Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers u₂ _)) _
  have huh_div : (d : ZMod α) ∣ uh - 1 := by
    obtain ⟨cu, hcu⟩ := hd_u₂
    have hpow_div : ((u₂ : ZMod α) - 1) ∣ uh - 1 := by
      cases h : (ZMod.cast y₁ : ℤ) with
      | ofNat k =>
        dsimp only [uh, uhUnit]
        rw [h, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
        simpa only [one_pow] using sub_dvd_pow_sub_pow (u₂ : ZMod α) 1 k
      | negSucc k =>
        obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow ((u₂⁻¹ : (ZMod α)ˣ) : ZMod α) 1 (k + 1)
        simp only [one_pow] at hq
        refine ⟨-(((u₂⁻¹ : (ZMod α)ˣ) : ZMod α) * q), ?_⟩
        dsimp only [uh, uhUnit]
        rw [h, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hq]
        have hu : (u₂ : ZMod α) * ((u₂⁻¹ : (ZMod α)ˣ) : ZMod α) = 1 := Units.mul_inv u₂
        linear_combination q * hu
    obtain ⟨qu, hqu⟩ := hpow_div
    exact ⟨cu * qu, by rw [hqu, hcu]; ring⟩
  have hwinv_val : ((wUnit⁻¹ : (ZMod α)ˣ) : ZMod α) = 1 + (1 - w) := by
    have hmul1 : ((wUnit⁻¹ : (ZMod α)ˣ) : ZMod α) * w = 1 := Units.inv_mul wUnit
    have hmul2 : (1 + (1 - w)) * w = 1 := by
      calc (1 + (1 - w)) * w = 1 - (w - 1) ^ 2 := by ring
        _ = 1 := by rw [hw_sq, sub_zero]
    calc ((wUnit⁻¹ : (ZMod α)ˣ) : ZMod α)
        = ((wUnit⁻¹ : (ZMod α)ˣ) : ZMod α) * ((1 + (1 - w)) * w) := by rw [hmul2, mul_one]
      _ = (((wUnit⁻¹ : (ZMod α)ˣ) : ZMod α) * w) * (1 + (1 - w)) := by ring
      _ = 1 + (1 - w) := by rw [hmul1, one_mul]
  have hrhsUnit_val : (rhsUnit : ZMod α) = uh + (t_exp : ZMod α) * (1 - w) := by
    have hwpow_val : ((wUnit⁻¹ ^ t_exp : (ZMod α)ˣ) : ZMod α) = 1 + (t_exp : ZMod α) * (1 - w) := by
      rw [Units.val_pow_eq_pow_val, hwinv_val,
        one_add_pow_of_sq_eq_zero' (by linear_combination hw_sq)]
    have huh_w : (uh - 1) * (1 - w) = 0 := by
      obtain ⟨c1, hc1⟩ := huh_div
      calc (uh - 1) * (1 - w) = (d * c1) * (-(w - 1)) := by rw [hc1]; ring
        _ = -c1 * ((d : ZMod α) * (w - 1)) := by ring
        _ = 0 := by rw [hd_w_zero, mul_zero]
    dsimp only [rhsUnit]
    rw [Units.val_mul, hwpow_val]
    change uh * (1 + (t_exp : ZMod α) * (1 - w)) = uh + (t_exp : ZMod α) * (1 - w)
    linear_combination (t_exp : ZMod α) * huh_w
  have hrhsUnit_x₀ : (rhsUnit : ZMod α) * x₀ = (1 + (qb : ZMod α) * S) * x₀ := by
    have hS_inv : S * x₀ * (Nat.gcdA x₀.val (α / d) : ZMod α) = S := by
      have hS_eq : S = (d : ZMod α) * (s₀ : ZMod α) := by
        rw [← ZMod.natCast_zmod_val S, hs₀, Nat.cast_mul]
      calc S * x₀ * (Nat.gcdA x₀.val (α / d) : ZMod α)
          = (s₀ : ZMod α) * ((d : ZMod α) * x₀ * (Nat.gcdA x₀.val (α / d) : ZMod α)) := by
              rw [hS_eq]; ring
        _ = (s₀ : ZMod α) * (d : ZMod α) := by rw [hd_x₀_inv]
        _ = S := by rw [hS_eq]; ring
    have ht_term : (t_exp : ZMod α) * (1 - w) * x₀ = (1 - w) * x₁ := by
      rw [ht_exp_cast, h1_sub_w]
      calc (Nat.gcdA x₀.val (α / d) : ZMod α) * x₁ * ((qₐ : ZMod α) * (S * x₀)) * x₀
          = (qₐ : ZMod α) * (S * x₀ * (Nat.gcdA x₀.val (α / d) : ZMod α)) * x₀ * x₁ := by ring
        _ = (qₐ : ZMod α) * (S * x₀) * x₁ := by rw [hS_inv]; ring
    rw [hrhsUnit_val]
    calc (uh + (t_exp : ZMod α) * (1 - w)) * x₀
        = uh * x₀ + (t_exp : ZMod α) * (1 - w) * x₀ := by ring
      _ = uh * x₀ + (1 - w) * x₁ := by rw [ht_term]
      _ = x₀ + (qb : ZMod α) * (S * x₀) := huh_x₀
      _ = (1 + (qb : ZMod α) * S) * x₀ := by ring
  have hd_rhs : (d : ZMod α) ∣ (rhsUnit : ZMod α) - 1 := by
    rw [hrhsUnit_val]
    have h1w_div : (d : ZMod α) ∣ 1 - w := by
      rw [h1_sub_w]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hS_div x₀) _
    have heq : uh + (t_exp : ZMod α) * (1 - w) - 1 = (uh - 1) + (t_exp : ZMod α) * (1 - w) := by
      ring
    rw [heq]
    exact dvd_add huh_div (dvd_mul_of_dvd_right h1w_div _)
  -- Show u₁ ^ s₀ ∈ Subgroup.zpowers u₂ and Nat.Coprime s₀ (orderOf u₁)
  have hu₁_pow_s₀_mem : u₁ ^ s₀ ∈ Subgroup.zpowers u₂ := by
    by_cases hSd : S = (d : ZMod α)
    · -- S = d: since 1 ≤ d ≤ α, either d = α (so nb ≡ 1) or d < α and s₀ = 1
      have hnb_pow_s₀ : ((u₁ ^ s₀ : (ZMod α)ˣ) : ZMod α) = (rhsUnit : ZMod α) := by
        rw [Units.val_pow_eq_pow_val, ← hnb_cast]
        rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hd_dvd_α) with hd_eq | hd_lt
        · have hd0 : (d : ZMod α) = 0 := by rw [hd_eq]; exact ZMod.natCast_self α
          have hnb1 : (nb : ZMod α) = 1 := by rw [hnb_eq]; push_cast; rw [hd0]; ring
          have hrhs1 : (rhsUnit : ZMod α) = 1 := by
            have h := hd_rhs; rw [hd0, zero_dvd_iff, sub_eq_zero] at h; exact h
          rw [hnb1, one_pow, hrhs1]
        · have hS_val_eq : S.val = d := by
            rw [hSd, ZMod.val_natCast, Nat.mod_eq_of_lt hd_lt]
          have hs₀_one : s₀ = 1 :=
            Nat.eq_of_mul_eq_mul_left hd_pos (hs₀.symm.trans (hS_val_eq.trans (mul_one d).symm))
          rw [hs₀_one, pow_one]
          refine zmod_eq_of_mul_eq_of_sub_one_dvd hd_dvd_α hcop_x₀ ?_ ?_ hd_rhs
          · rw [hrhsUnit_x₀, hSd, hnb_eq]; push_cast; ring
          · rw [hnb_eq]; push_cast; exact ⟨(qb : ZMod α), by ring⟩
      rw [Units.ext hnb_pow_s₀]
      exact hrhsUnit_mem
    · -- S ≠ d: 2 ∣ d, (S - d).val = α / 2, and p = 2
      have hd_even : 2 ∣ d := by
        by_contra hd_odd
        have hsum_dvd : d ∣ ∑ j ∈ Finset.range d, j := by
          have h1 := Finset.sum_range_id_mul_two d
          have h2 : 2 ∣ d - 1 := by omega
          obtain ⟨k, hk⟩ := h2
          rw [hk, show d * (2 * k) = (d * k) * 2 by ring] at h1
          exact ⟨k, Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2) h1⟩
        obtain ⟨c, hc⟩ := hsum_dvd
        have hsum_cast : ∑ j ∈ Finset.range d, (j : ZMod α) = (d : ZMod α) * (c : ZMod α) := by
          have h1 := congrArg (fun n : ℕ ↦ (n : ZMod α)) hc
          simpa [Nat.cast_sum, Nat.cast_mul] using h1
        apply hSd
        calc S = (d : ZMod α) + ((d : ZMod α) * (c : ZMod α)) * (w - 1) := by
              rw [hS_lin, hsum_cast]
          _ = (d : ZMod α) + (c : ZMod α) * ((d : ZMod α) * (w - 1)) := by ring
          _ = (d : ZMod α) := by rw [hd_w_zero, mul_zero, add_zero]
      -- In ZMod (p ^ m), 2 ∣ d implies p = 2, so α = 2 ^ m and d = 2 ^ c with 1 ≤ c < m
      have hp2 : p = 2 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
          (Nat.prime_two.dvd_of_dvd_pow (dvd_trans hd_even hd_dvd_α))).symm
      subst hp2
      obtain ⟨c, hc_le, hd_pow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd_dvd_α
      have hc_pos : 1 ≤ c := by
        rcases eq_or_lt_of_le (Nat.zero_le c) with rfl | hpos
        · simp [hd_pow] at hd_even
        · exact hpos
      have hc_lt : c < m := by
        rcases eq_or_lt_of_le hc_le with hcm | hlt
        · exfalso; apply hSd
          rw [hcm] at hd_pow
          have hd0 : (d : ZMod (2 ^ m)) = 0 := by rw [hd_pow]; exact ZMod.natCast_self (2 ^ m)
          have hS0 : S = 0 := by
            rw [← ZMod.natCast_zmod_val S, hs₀, hd_pow, Nat.cast_mul, ZMod.natCast_self, zero_mul]
          rw [hS0, hd0]
        · exact hlt
      -- Since 2 * (S - d) = 0 and S ≠ d, (S - d).val = 2 ^ (m - 1), so S = d + 2 ^ (m - 1)
      have hdvd_2z : 2 ^ m ∣ 2 * (S - (d : ZMod (2 ^ m))).val := by
        have h1 : (((2 * (S - (d : ZMod (2 ^ m))).val : ℕ) : ZMod (2 ^ m))) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact htwo_Sd
        exact (ZMod.natCast_eq_zero_iff _ (2 ^ m)).mp h1
      have hz_pos : 0 < (S - (d : ZMod (2 ^ m))).val := by
        rw [Nat.pos_iff_ne_zero]
        intro h0; apply hSd
        rw [← sub_eq_zero, ← ZMod.natCast_zmod_val (S - (d : ZMod (2 ^ m))), h0, Nat.cast_zero]
      have hz_lt : (S - (d : ZMod (2 ^ m))).val < 2 ^ m := ZMod.val_lt _
      have hz_half : 2 * (S - (d : ZMod (2 ^ m))).val = 2 ^ m := by
        obtain ⟨k, hk⟩ := hdvd_2z
        have hk_pos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h0 | hpos
          · rw [h0, mul_zero] at hk; omega
          · exact hpos
        have hlt2 : 2 ^ m * k < 2 ^ m * 2 := by
          rw [← hk, mul_comm 2]; exact Nat.mul_lt_mul_of_pos_right hz_lt (by omega : 0 < 2)
        have hk_lt : k < 2 := Nat.lt_of_mul_lt_mul_left hlt2
        have hk1 : k = 1 := by omega
        rw [hk, hk1, mul_one]
      have hz_val_eq : (S - (d : ZMod (2 ^ m))).val = 2 ^ (m - 1) := by
        have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        omega
      have hS_eq_sum : S = (2 ^ c : ZMod (2 ^ m)) + (2 ^ (m - 1) : ZMod (2 ^ m)) := by
        have h1 : S - (d : ZMod (2 ^ m)) = ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by
          rw [← hz_val_eq, ZMod.natCast_zmod_val]
        push_cast at h1
        rw [hd_pow] at h1
        push_cast at h1
        linear_combination h1
      -- Show c ≤ m - 2 (if c = m - 1, S = 0, contradicting gcd(S.val * x₀.val, 2^m) = d > 0)
      have hc_le_m2 : c ≤ m - 2 := by
        by_contra hgt
        have hc_eq : c = m - 1 := by omega
        have hS0 : S = 0 := by
          rw [hS_eq_sum, hc_eq, ← two_mul, ← pow_succ', show m - 1 + 1 = m by omega]
          exact_mod_cast ZMod.natCast_self (2 ^ m)
        have hgcd0 := hSx₀_gcd
        rw [hS0, zero_mul, ZMod.val_zero, Nat.gcd_zero_left] at hgcd0
        have hlt2 : d < α := by
          dsimp only [α]; rw [hd_pow]
          exact Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      -- Thus s₀ = 1 + 2 ^ (m - 1 - c)
      have hs₀_eq : s₀ = 1 + 2 ^ (m - 1 - c) := by
        have hS_val_eq : S.val = 2 ^ c * (1 + 2 ^ (m - 1 - c)) := by
          have hlt_m : 2 ^ c * (1 + 2 ^ (m - 1 - c)) < 2 ^ m := by
            have hpow : 2 ^ c * (1 + 2 ^ (m - 1 - c)) = 2 ^ c + 2 ^ (m - 1) := by
              rw [mul_add, mul_one, ← pow_add, show c + (m - 1 - c) = m - 1 by omega]
            rw [hpow]
            have h1 : 2 ^ c < 2 ^ (m - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
            have h2 : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ', two_mul]
            omega
          have hcast : ((2 ^ c * (1 + 2 ^ (m - 1 - c)) : ℕ) : ZMod (2 ^ m)) = S := by
            push_cast
            rw [hS_eq_sum, mul_add, mul_one, ← pow_add, show c + (m - 1 - c) = m - 1 by omega]
          rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_m]
        rw [hd_pow] at hs₀
        exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) c) (hs₀.symm.trans hS_val_eq)
      rcases eq_or_lt_of_le hc_pos with hc1 | hc_ge2
      · -- Case c = 1: d = 2, nb^(2^(m-2)) = 1, and u₁ ^ s₀ = rhsUnit * wUnit ^ (qb % 2)
        subst hc1
        have hnb_s₀_val : (nb : ZMod (2 ^ m)) ^ s₀ = 1 + 2 * (qb : ZMod (2 ^ m)) := by
          have hnb_c : (nb : ZMod (2 ^ m)) = 1 + 2 * (qb : ZMod (2 ^ m)) := by
            rw [hnb_eq, hd_pow]; push_cast; ring
          obtain ⟨k, hk⟩ := zmod_two_pow_one_add_two_mul_pow_two_pow (m := m) hc_le_m2 qb
          have hm_exp : m - 2 + 2 = m := by omega
          rw [hm_exp, ZMod.natCast_self, zero_mul, sub_eq_zero] at hk
          rw [hs₀_eq, pow_add, pow_one, show m - 1 - 1 = m - 2 by omega, hnb_c, hk, mul_one]
        let rhsUnit' : (ZMod (2 ^ m))ˣ := rhsUnit * wUnit ^ (qb % 2)
        have hrhs'_mem : rhsUnit' ∈ Subgroup.zpowers u₂ :=
          Subgroup.mul_mem _ hrhsUnit_mem (Subgroup.pow_mem _ (Subgroup.zpow_mem_zpowers u₂ _) _)
        have h2_half : (2 : ZMod (2 ^ m)) * (2 ^ (m - 1) : ZMod (2 ^ m)) = 0 := by
          have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          have h0 : ((2 * 2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
            rw [← hp]; exact ZMod.natCast_self (2 ^ m)
          push_cast at h0
          exact h0
        have hw_c1 : w = 1 + (2 ^ (m - 1) : ZMod (2 ^ m)) := by
          have hS2 : S = 1 + w := by
            dsimp only [S]
            rw [hd_pow, pow_one, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
          rw [hS_eq_sum, pow_one] at hS2
          linear_combination -hS2
        have hrhs'_eq :
            ((u₁ ^ s₀ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) = (rhsUnit' : ZMod (2 ^ m)) := by
          rw [Units.val_pow_eq_pow_val, ← hnb_cast]
          have hrhs'_val : (rhsUnit' : ZMod (2 ^ m)) =
              (rhsUnit : ZMod (2 ^ m)) +
                ((qb % 2 : ℕ) : ZMod (2 ^ m)) * (2 ^ (m - 1) : ZMod (2 ^ m)) := by
            have hsq_half : ((2 ^ (m - 1) : ZMod (2 ^ m))) ^ 2 = 0 := by
              have h1 : (2 ^ (m - 1) : ZMod (2 ^ m)) = w - 1 := by linear_combination -hw_c1
              rw [h1]; exact hw_sq
            have hwpow : ((wUnit ^ (qb % 2) : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) =
                1 + ((qb % 2 : ℕ) : ZMod (2 ^ m)) * (2 ^ (m - 1) : ZMod (2 ^ m)) := by
              rw [Units.val_pow_eq_pow_val]
              change w ^ (qb % 2) = _
              rw [hw_c1, one_add_pow_of_sq_eq_zero' hsq_half]
            have hrhs_half : ((rhsUnit : ZMod (2 ^ m)) - 1) * (2 ^ (m - 1) : ZMod (2 ^ m)) = 0 := by
              obtain ⟨cr, hcr⟩ := hd_rhs
              rw [hd_pow, pow_one, Nat.cast_ofNat] at hcr
              calc ((rhsUnit : ZMod (2 ^ m)) - 1) * (2 ^ (m - 1) : ZMod (2 ^ m))
                  = cr * ((2 : ZMod (2 ^ m)) * (2 ^ (m - 1) : ZMod (2 ^ m))) := by
                      rw [hcr]; ring
                _ = 0 := by rw [h2_half, mul_zero]
            dsimp only [rhsUnit']
            rw [Units.val_mul, hwpow]
            linear_combination ((qb % 2 : ℕ) : ZMod (2 ^ m)) * hrhs_half
          have hd_rhs' : (d : ZMod (2 ^ m)) ∣ (rhsUnit' : ZMod (2 ^ m)) - 1 := by
            rw [hrhs'_val, add_sub_right_comm]
            refine dvd_add hd_rhs (dvd_mul_of_dvd_right ?_ ((qb % 2 : ℕ) : ZMod (2 ^ m)))
            rw [hd_pow, pow_one, Nat.cast_ofNat]
            refine ⟨(2 ^ (m - 2) : ZMod (2 ^ m)), ?_⟩
            rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
          refine zmod_eq_of_mul_eq_of_sub_one_dvd hd_dvd_α hcop_x₀ ?_ ?_ hd_rhs'
          · dsimp only [α] at hrhsUnit_x₀
            rw [hnb_s₀_val, hrhs'_val, add_mul, add_mul, hrhsUnit_x₀, hS_eq_sum, pow_one]
            have heven_qb : ((qb : ZMod (2 ^ m)) + ((qb % 2 : ℕ) : ZMod (2 ^ m))) *
                (2 ^ (m - 1) : ZMod (2 ^ m)) = 0 := by
              obtain ⟨kq, hkq⟩ : 2 ∣ qb + qb % 2 := by omega
              have hcast : (qb : ZMod (2 ^ m)) + ((qb % 2 : ℕ) : ZMod (2 ^ m)) =
                  2 * (kq : ZMod (2 ^ m)) := by
                have h1 := congrArg (fun n : ℕ ↦ (n : ZMod (2 ^ m))) hkq
                push_cast at h1; exact h1
              calc ((qb : ZMod (2 ^ m)) + ((qb % 2 : ℕ) : ZMod (2 ^ m))) *
                      (2 ^ (m - 1) : ZMod (2 ^ m))
                  = (kq : ZMod (2 ^ m)) * ((2 : ZMod (2 ^ m)) * (2 ^ (m - 1) : ZMod (2 ^ m))) := by
                      rw [hcast]; ring
                _ = 0 := by rw [h2_half, mul_zero]
            calc 1 * x₀ + 2 * (qb : ZMod (2 ^ m)) * x₀
                = (1 + 2 * (qb : ZMod (2 ^ m))) * x₀ := by ring
              _ = (1 + 2 * (qb : ZMod (2 ^ m))) * x₀ +
                    (((qb : ZMod (2 ^ m)) + ((qb % 2 : ℕ) : ZMod (2 ^ m))) *
                      (2 ^ (m - 1) : ZMod (2 ^ m))) * x₀ := by rw [heven_qb, zero_mul, add_zero]
              _ = (1 + (qb : ZMod (2 ^ m)) * (2 + (2 ^ (m - 1) : ZMod (2 ^ m)))) * x₀ +
                    ((qb % 2 : ℕ) : ZMod (2 ^ m)) * (2 ^ (m - 1) : ZMod (2 ^ m)) * x₀ := by ring
          · rw [hnb_s₀_val, hd_pow, pow_one, Nat.cast_ofNat]
            exact ⟨(qb : ZMod (2 ^ m)), by ring⟩
        rw [Units.ext hrhs'_eq]
        exact hrhs'_mem
      · -- Case c ≥ 2: 2-adic binomial expansion gives nb ^ s₀ = rhsUnit in ZMod (2 ^ m)
        obtain ⟨y, hy_eq, ⟨ky, rfl⟩⟩ :=
          zmod_two_pow_one_add_mul_pow_two_pow (m := m) (c := c) (by omega : 1 ≤ c)
            (by omega : 1 ≤ m - 1 - c) qb
        have hm0 : ((2 ^ (2 * c + (m - 1 - c) - 1) : ℕ) : ZMod (2 ^ m)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ (2 ^ m)).mpr (Nat.pow_dvd_pow 2 (by omega))
        rw [hm0, zero_mul, add_zero] at hy_eq
        have hnb_s₀_val : (nb : ZMod (2 ^ m)) ^ s₀ = 1 + (qb : ZMod (2 ^ m)) * S := by
          have hnb_c : (nb : ZMod (2 ^ m)) =
              1 + (qb : ZMod (2 ^ m)) * (2 ^ c : ZMod (2 ^ m)) := by
            rw [hnb_eq, hd_pow]; push_cast; rfl
          have hzero_cross : (qb : ZMod (2 ^ m)) ^ 2 * (2 ^ (m - 1 + c) : ZMod (2 ^ m)) = 0 := by
            have h0 : ((2 ^ (m - 1 + c) : ℕ) : ZMod (2 ^ m)) = 0 :=
              (ZMod.natCast_eq_zero_iff _ (2 ^ m)).mpr (Nat.pow_dvd_pow 2 (by omega))
            push_cast at h0
            rw [h0, mul_zero]
          rw [hs₀_eq, pow_add, pow_one, hnb_c, hy_eq, hS_eq_sum]
          calc (1 + (qb : ZMod (2 ^ m)) * (2 ^ c : ZMod (2 ^ m))) *
                  (1 + (2 ^ (m - 1 - c) : ZMod (2 ^ m)) *
                    ((qb : ZMod (2 ^ m)) * (2 ^ c : ZMod (2 ^ m))))
              = 1 + (qb : ZMod (2 ^ m)) *
                  ((2 ^ c : ZMod (2 ^ m)) + ((2 ^ (m - 1 - c) * 2 ^ c : ZMod (2 ^ m)))) +
                  (qb : ZMod (2 ^ m)) ^ 2 *
                    ((2 ^ (m - 1 - c) * 2 ^ c * 2 ^ c : ZMod (2 ^ m))) := by ring
            _ = 1 + (qb : ZMod (2 ^ m)) *
                  ((2 ^ c : ZMod (2 ^ m)) + (2 ^ (m - 1) : ZMod (2 ^ m))) +
                  (qb : ZMod (2 ^ m)) ^ 2 * (2 ^ (m - 1 + c) : ZMod (2 ^ m)) := by
                rw [← pow_add, ← pow_add, show m - 1 - c + c = m - 1 by omega]
            _ = 1 + (qb : ZMod (2 ^ m)) *
                  ((2 ^ c : ZMod (2 ^ m)) + (2 ^ (m - 1) : ZMod (2 ^ m))) := by
                rw [hzero_cross, add_zero]
        have hnb_pow_s₀ :
            ((u₁ ^ s₀ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) = (rhsUnit : ZMod (2 ^ m)) := by
          rw [Units.val_pow_eq_pow_val, ← hnb_cast]
          refine zmod_eq_of_mul_eq_of_sub_one_dvd hd_dvd_α hcop_x₀ ?_ ?_ hd_rhs
          · rw [hnb_s₀_val, hrhsUnit_x₀]
          · rw [hnb_s₀_val, hd_pow, Nat.cast_pow]; push_cast
            refine ⟨(qb : ZMod (2 ^ m)) * (1 + (2 ^ (m - 1 - c) : ZMod (2 ^ m))), ?_⟩
            rw [hS_eq_sum]
            have hpow_c : (2 ^ c : ZMod (2 ^ m)) * (2 ^ (m - 1 - c) : ZMod (2 ^ m)) =
                (2 ^ (m - 1) : ZMod (2 ^ m)) := by
              rw [← pow_add, show c + (m - 1 - c) = m - 1 by omega]
            calc 1 + (qb : ZMod (2 ^ m)) *
                    ((2 ^ c : ZMod (2 ^ m)) + (2 ^ (m - 1) : ZMod (2 ^ m))) - 1
                = (qb : ZMod (2 ^ m)) *
                    ((2 ^ c : ZMod (2 ^ m)) +
                      (2 ^ c : ZMod (2 ^ m)) * (2 ^ (m - 1 - c) : ZMod (2 ^ m))) := by
                    rw [hpow_c]; ring
              _ = (2 ^ c : ZMod (2 ^ m)) *
                    ((qb : ZMod (2 ^ m)) * (1 + (2 ^ (m - 1 - c) : ZMod (2 ^ m)))) := by ring
        rw [Units.ext hnb_pow_s₀]
        exact hrhsUnit_mem
  have hcop_s₀_ord : Nat.Coprime s₀ (orderOf u₁) := by
    obtain ⟨k_ord, _, hord_pow⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hu₁)
    rw [hord_pow]
    rcases eq_or_lt_of_le (Nat.zero_le k_ord) with rfl | hk_pos
    · simp
    · refine Nat.Coprime.pow_right k_ord (hp.coprime_iff_not_dvd.mpr fun hps ↦ ?_).symm
      have hpd_dvd : p * d ∣ S.val := by
        rw [hs₀, mul_comm d s₀]; exact mul_dvd_mul_right hps d
      have hpd_α : p * d ∣ p ^ m := by
        obtain ⟨c, hc_le, hd_pow⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd_α
        have hc_lt : c < m := by
          rcases eq_or_lt_of_le hc_le with hcm | hlt
          · exfalso
            rw [hcm] at hd_pow
            have hu₁_eq1 : u₁ = 1 := by
              apply Units.ext
              have hval1 : ((1 + qb * p ^ m : ℕ) : ZMod (p ^ m)) = 1 := by
                rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self, mul_zero,
                  add_zero]
              rw [← hnb_cast]
              change ((nb : ℕ) : ZMod (p ^ m)) = 1
              rw [hnb_eq, hd_pow]
              exact hval1
            rw [hu₁_eq1, orderOf_one] at hord_pow
            have := Nat.one_lt_pow (Nat.ne_of_gt hk_pos) hp.one_lt
            omega
          · exact hlt
        rw [hd_pow, ← pow_succ']
        exact Nat.pow_dvd_pow p (by omega)
      have hpd_gcd : p * d ∣ Nat.gcd (S.val * x₀.val) (p ^ m) :=
        Nat.dvd_gcd (dvd_mul_of_dvd_left hpd_dvd _) hpd_α
      have hgcd_eq : Nat.gcd (S.val * x₀.val) (p ^ m) = d := by
        rw [Nat.gcd_comm, Nat.gcd_rec, ← ZMod.val_mul]
        exact hSx₀_gcd
      rw [hgcd_eq] at hpd_gcd
      have := Nat.le_of_dvd hd_pos hpd_gcd
      nlinarith [hp.two_le]
  have hbez : (1 : ℤ) = (s₀ : ℤ) * Nat.gcdA s₀ (orderOf u₁) +
      (orderOf u₁ : ℤ) * Nat.gcdB s₀ (orderOf u₁) := by
    have h := Nat.gcd_eq_gcd_ab s₀ (orderOf u₁)
    rwa [hcop_s₀_ord.gcd_eq_one, Nat.cast_one] at h
  have hu₁_eq : u₁ = (u₁ ^ s₀) ^ Nat.gcdA s₀ (orderOf u₁) := by
    calc u₁ = u₁ ^ (1 : ℤ) := (zpow_one u₁).symm
      _ = u₁ ^ ((s₀ : ℤ) * Nat.gcdA s₀ (orderOf u₁) +
            (orderOf u₁ : ℤ) * Nat.gcdB s₀ (orderOf u₁)) := by rw [← hbez]
      _ = (u₁ ^ s₀) ^ Nat.gcdA s₀ (orderOf u₁) *
            (u₁ ^ orderOf u₁) ^ Nat.gcdB s₀ (orderOf u₁) := by
          rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = (u₁ ^ s₀) ^ Nat.gcdA s₀ (orderOf u₁) := by
          rw [pow_orderOf_eq_one, one_zpow, mul_one]
  rw [hu₁_eq]
  exact Subgroup.zpowers_le.mpr (Subgroup.zpow_mem _ hu₁_pow_s₀_mem _)

/-! ### 2. Isomorphism Classification for Split Metacyclic $p$-Groups -/

/-- **Prime-power isomorphism criterion on `SplitMetacyclicGroup`** (`arXiv:2512.24546`,
Section 2, Corollary 2.4 / Fact 2.3): for a prime $p$, integers $m, n \ge 1$, and units
$u_1, u_2 \in (\mathbb{Z}/p^m\mathbb{Z})^\times$ of order dividing $p^n$,
$M(p^m, p^n, u_1) \simeq M(p^m, p^n, u_2)$ if and only if
$\langle u_1 \rangle = \langle u_2 \rangle$ as subgroups of $(\mathbb{Z}/p^m\mathbb{Z})^\times$. -/
theorem splitMetacyclicGroup_primePow_mulEquiv_iff {p m n : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {u₁ u₂ : (ZMod (p ^ m))ˣ}
    (hu₁ : u₁ ^ (p ^ n) = 1) (hu₂ : u₂ ^ (p ^ n) = 1) :
    Nonempty (SplitMetacyclicGroup (p ^ m) (p ^ n) u₁ hu₁ ≃*
        SplitMetacyclicGroup (p ^ m) (p ^ n) u₂ hu₂) ↔
      Subgroup.zpowers u₁ = Subgroup.zpowers u₂ := by
  have hm_pow : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
  have hn_pow : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  refine ⟨fun ⟨Φ⟩ ↦ ?_, fun hzp ↦ ⟨(mulEquivOfZpowersEq hm_pow hn_pow hu₁ hzp).symm⟩⟩
  exact le_antisymm
    (zpowers_le_of_mulEquiv_primePow hp hm hn hu₁ hu₂ Φ)
    (zpowers_le_of_mulEquiv_primePow hp hm hn hu₂ hu₁ Φ.symm)

/-- **Corollary 2.4** (`arXiv:2512.24546`, Section 2, `cor:isom-Gpmn`): for a prime $p$,
integers $m, n \ge 1$, and integers $k_1, k_2$ satisfying $k_i^{p^n} \equiv 1 \pmod{p^m}$,
$G(p, m, n, k_1) \simeq G(p, m, n, k_2)$ if and only if there exists
$v \in (\mathbb{Z}/p^n\mathbb{Z})^\times$ such that $k_2 \equiv k_1^v \pmod{p^m}$. -/
theorem splitMetacyclicPresentation_mulEquiv_iff {p m n : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {k₁ k₂ : ℤ}
    (hk₁ : (k₁ : ZMod (p ^ m)) ^ (p ^ n) = 1)
    (hk₂ : (k₂ : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    Nonempty (SplitMetacyclicPresentation p m n k₁ ≃* SplitMetacyclicPresentation p m n k₂) ↔
      ∃ v : (ZMod (p ^ n))ˣ,
        (k₂ : ZMod (p ^ m)) = (k₁ : ZMod (p ^ m)) ^ (v : ZMod (p ^ n)).val := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let u₁ := splitPresentationUnit hp hn hk₁
  let u₂ := splitPresentationUnit hp hn hk₂
  have hu₁ : u₁ ^ (p ^ n) = 1 := splitPresentationUnit_pow hp hn hk₁
  have hu₂ : u₂ ^ (p ^ n) = 1 := splitPresentationUnit_pow hp hn hk₂
  have hpres_iff :
      Nonempty (SplitMetacyclicPresentation p m n k₁ ≃* SplitMetacyclicPresentation p m n k₂) ↔
        Nonempty (SplitMetacyclicGroup (p ^ m) (p ^ n) u₁ hu₁ ≃*
          SplitMetacyclicGroup (p ^ m) (p ^ n) u₂ hu₂) := by
    let e₁ := splitPresentationMulEquiv hp hn hk₁
    let e₂ := splitPresentationMulEquiv hp hn hk₂
    exact ⟨fun ⟨φ⟩ ↦ ⟨(e₁.symm.trans φ).trans e₂⟩, fun ⟨ψ⟩ ↦ ⟨(e₁.trans ψ).trans e₂.symm⟩⟩
  rw [hpres_iff, splitMetacyclicGroup_primePow_mulEquiv_iff hp hm hn hu₁ hu₂]
  constructor
  · intro hzp
    have hm_pow : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
    have hn_pow : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
    obtain ⟨v, hcop, hv⟩ := exists_coprime_exponent_of_zpowers_eq hm_pow hn_pow hu₁ hzp
    let uv : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime v hcop
    have huv_val : (uv : ZMod (p ^ n)).val = v % (p ^ n) := by
      have h1 : (uv : ZMod (p ^ n)) = (v : ZMod (p ^ n)) := ZMod.coe_unitOfCoprime v hcop
      rw [← ZMod.natCast_zmod_val (uv : ZMod (p ^ n))] at h1
      have hmod := (ZMod.natCast_eq_natCast_iff' (uv : ZMod (p ^ n)).val v (p ^ n)).mp h1
      rwa [Nat.mod_eq_of_lt (ZMod.val_lt (uv : ZMod (p ^ n)))] at hmod
    refine ⟨uv, ?_⟩
    have hv_pow : u₁ ^ (uv : ZMod (p ^ n)).val = u₂ := by
      rw [huv_val]
      rw [← Nat.div_add_mod v (p ^ n), pow_add, pow_mul, hu₁, one_pow, one_mul] at hv
      exact hv
    have hval := congrArg Units.val hv_pow
    simpa [u₁, u₂, Units.val_pow_eq_pow_val] using hval.symm
  · rintro ⟨v, hv⟩
    let vNat : ℕ := (v : ZMod (p ^ n)).val
    have hu₂_eq : u₂ = u₁ ^ vNat := by
      apply Units.ext
      simpa [u₁, u₂, vNat, Units.val_pow_eq_pow_val] using hv
    have hle_right : Subgroup.zpowers u₂ ≤ Subgroup.zpowers u₁ :=
      Subgroup.zpowers_le.mpr (hu₂_eq ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers u₁) vNat)
    have hcop_v : Nat.Coprime vNat (orderOf u₁) :=
      Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hu₁) (ZMod.val_coe_unit_coprime v)
    have hbez : (1 : ℤ) = (vNat : ℤ) * Nat.gcdA vNat (orderOf u₁) +
        (orderOf u₁ : ℤ) * Nat.gcdB vNat (orderOf u₁) := by
      have h := Nat.gcd_eq_gcd_ab vNat (orderOf u₁)
      rwa [hcop_v.gcd_eq_one, Nat.cast_one] at h
    have hu₁_eq : u₁ = u₂ ^ Nat.gcdA vNat (orderOf u₁) := by
      calc u₁ = u₁ ^ (1 : ℤ) := (zpow_one u₁).symm
        _ = u₁ ^ ((vNat : ℤ) * Nat.gcdA vNat (orderOf u₁) +
              (orderOf u₁ : ℤ) * Nat.gcdB vNat (orderOf u₁)) := by rw [← hbez]
        _ = (u₁ ^ vNat) ^ Nat.gcdA vNat (orderOf u₁) *
              (u₁ ^ orderOf u₁) ^ Nat.gcdB vNat (orderOf u₁) := by
            rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = u₂ ^ Nat.gcdA vNat (orderOf u₁) := by
            rw [← hu₂_eq, pow_orderOf_eq_one, one_zpow, mul_one]
    have hle_left : Subgroup.zpowers u₁ ≤ Subgroup.zpowers u₂ :=
      Subgroup.zpowers_le.mpr (hu₁_eq ▸ Subgroup.zpow_mem_zpowers u₂ _)
    exact le_antisymm hle_left hle_right

/-- **Theorem 1.1(II)** (`arXiv:2512.24546`, Section 1, `thm:metamaintheorem`):
for a prime $p$, integers $m, n \ge 1$, and integers $k_1, k_2$ satisfying
$k_i^{p^n} \equiv 1 \pmod{p^m}$, $G(p, m, n, k_1) \simeq G(p, m, n, k_2)$ if and only if
there exists $v \in (\mathbb{Z}/p^n\mathbb{Z})^\times$ with $k_2 \equiv k_1^v \pmod{p^m}$. -/
theorem mainTheorem_part2 {p m n : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hn : 1 ≤ n) {k₁ k₂ : ℤ}
    (hk₁ : (k₁ : ZMod (p ^ m)) ^ (p ^ n) = 1)
    (hk₂ : (k₂ : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    Nonempty (SplitMetacyclicPresentation p m n k₁ ≃* SplitMetacyclicPresentation p m n k₂) ↔
      ∃ v : (ZMod (p ^ n))ˣ,
        (k₂ : ZMod (p ^ m)) = (k₁ : ZMod (p ^ m)) ^ (v : ZMod (p ^ n)).val :=
  splitMetacyclicPresentation_mulEquiv_iff hp hm hn hk₁ hk₂

end Papers.arxiv_2512_24546
