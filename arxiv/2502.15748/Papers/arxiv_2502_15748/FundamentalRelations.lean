module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Ameri, Behnam Afshar, "Zariski
   topology of (Krasner) hyperrings", arXiv:2502.15748 (v1), https://arxiv.org/abs/2502.15748.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15748.ZariskiTopology
public import Mathlib.Data.ZMod.Basic

/-!
# Section 4 (Part 1): Fundamental Relation `γ*`, Strongly Regular Relations, and 8-Element Example

This module formalizes the first part of Section 4 (`\label{sec4}`, Definition `\ref{iv-1}`
through the explicit 8-element Krasner hyperring example on lines 927–966) of Reza Ameri and
Behnam Afshar, *Zariski topology of (Krasner) hyperrings* (`arXiv:2502.15748v1`):
- Fundamental relation `γ*` and fundamental ring `R / γ*` (Definition `\ref{iv-1}`),
- Normality of `ρ(0)`, coset formula `ρ(x) = x + ρ(0)` (Lemma `\ref{22A}`), strong regularity
  modulo `I ⊇ γ*(0)` (Lemma `\ref{22B}`), complete lattice isomorphism `𝒮ℛ(R) ≃o ℐ(γ*(0))`
  (Theorem, line 830), ring isomorphism `R / ρ ≃+* R / ρ(0)` (Corollary, line 858), and
  normality criterion `I.IsNormal ↔ γ*(0) ≤ I` (Corollary, line 880),
- Prime and primitive strongly regular relations (Definition, line 901),
- Complete constructive verification of the 8-element Krasner hyperring `Ex8 = {0,1,a,b,c,d,e,f}`
  (Example, lines 927–966), including `γ*(0) = {0, c}` (primitive, not prime),
  `Ex8 / γ* ≃+* ZMod 4`, `Ex8 ⧸ √(γ*(0)) ≃+* ZMod 2`, the non-normal maximal hyperideal
  `M = {0, b, d, f}`, and `Spec(Ex8) = {M, √(γ*(0))}`.
-/

@[expose] public section

namespace Papers.arxiv_2502_15748

universe u

section StronglyRegularAndFundamental
variable {R : Type u} [CommKrasnerHyperring R]

/-- Definition `\ref{iv-1}`: The fundamental equivalence relation `γ*` on `R`, characterized via
finite chains in finite hypersums (`gammaStarRel R`) and equivalently via membership in a single
finite hypersum (`gammaStar R`). -/
theorem def4_1_gammaStar (a b : R) :
    (gammaStar R a b ↔ gammaStarRel R a b) ∧
      (gammaStar R a b ↔ ∃ l : List R, a ∈ haddList l ∧ b ∈ haddList l) ∧
      (∀ ρ : StronglyRegularRel R, gammaStar R ≤ ρ) :=
  ⟨Iff.rfl, gammaStar_iff_exists_haddList, gammaStar_le⟩

/-- Proposition (Section 4, line 785) & Corollary (line 880): For any strongly regular relation
`ρ` on `R`, `ρ(0)` is a normal hyperideal of `R`, and a hyperideal `I` of `R` is normal if and
only if `γ*(0) ≤ I`. -/
theorem prop4_2_normal_iff_gammaStarZero_le (ρ : StronglyRegularRel R) (I : Hyperideal R) :
    ρ.zeroHyperideal.IsNormal ∧ (I.IsNormal ↔ gammaStarZero R ≤ I) :=
  ⟨ρ.zeroHyperideal_isNormal, Hyperideal.isNormal_iff_gammaStarZero_le⟩

/-- Lemma `\ref{22A}`: For every strongly regular relation `ρ ∈ 𝒮ℛ(R)` and every `x ∈ R`,
the equivalence class `ρ(x)` coincides with the left coset `x + ρ(0)`. -/
theorem lem22A_equivClass_eq_haddLeft (ρ : StronglyRegularRel R) (x : R) :
    ρ.equivClass x = haddLeft x (ρ.zeroHyperideal : Set R) := by
  ext y
  rw [StronglyRegularRel.mem_equivClass, mem_haddLeft_iff]
  constructor
  · intro hxy
    have hq : ρ.zeroHyperideal.toAddSubhypergroup.quotientRel x y := by
      rw [← StronglyRegularRel.ofNormalHyperideal_apply ρ.zeroHyperideal ρ.zeroHyperideal_isNormal,
        StronglyRegularRel.ofNormalHyperideal_zeroHyperideal]
      exact hxy
    rcases mem_haddRight_iff.mp (AddSubhypergroup.quotientRel_iff_mem_haddRight.mp hq) with
      ⟨u, hu, hy⟩
    have hy' : y ∈ HyperAdd.hadd x (-u) := by
      have hrev := (Polygroup.mem_hadd_rev hy).2
      rwa [AddCanonicalHypergroup.hadd_comm] at hrev
    exact ⟨-u, ρ.zeroHyperideal.neg_mem hu, hy'⟩
  · rintro ⟨u, hu, hy⟩
    have hy' : x ∈ HyperAdd.hadd (-u) y := by
      have hrev : x ∈ HyperAdd.hadd y (-u) := (Polygroup.mem_hadd_rev hy).1
      rwa [AddCanonicalHypergroup.hadd_comm] at hrev
    have hq : ρ.zeroHyperideal.toAddSubhypergroup.quotientRel x y :=
      AddSubhypergroup.quotientRel_iff_mem_haddRight.mpr
        (mem_haddRight_iff.mpr ⟨-u, ρ.zeroHyperideal.neg_mem hu, hy'⟩)
    rw [← StronglyRegularRel.ofNormalHyperideal_apply ρ.zeroHyperideal ρ.zeroHyperideal_isNormal,
      StronglyRegularRel.ofNormalHyperideal_zeroHyperideal] at hq
    exact hq

end StronglyRegularAndFundamental

/-- Lemma `\ref{22B}` & Theorem (Section 4, line 830): Every hyperideal `I` containing `γ*(0)`
induces a strongly regular congruence relation, and `ρ ↦ ρ(0)` is a complete lattice isomorphism
`𝒮ℛ(R) ≃o {I : Hyperideal R // γ*(0) ≤ I}` preserving joins and meets. -/
def thm4_3_stronglyRegularRelOrderIso (R : Type u) [CommKrasnerHyperring R] :
    StronglyRegularRel R ≃o {I : Hyperideal R // gammaStarZero R ≤ I} :=
  StronglyRegularRel.orderIsoNormalHyperideal.trans
    { toEquiv := Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ Hyperideal.isNormal_iff_gammaStarZero_le
      map_rel_iff' := Iff.rfl }

section StronglyRegularAndFundamental
variable {R : Type u} [CommKrasnerHyperring R]

theorem thm4_3_lattice_operations (ρ σ : StronglyRegularRel R) :
    (ρ ⊔ σ).zeroHyperideal = ρ.zeroHyperideal ⊔ σ.zeroHyperideal ∧
      (ρ ⊓ σ).zeroHyperideal = ρ.zeroHyperideal ⊓ σ.zeroHyperideal := by
  let iso := thm4_3_stronglyRegularRelOrderIso R
  exact ⟨congrArg Subtype.val (iso.map_sup ρ σ), congrArg Subtype.val (iso.map_inf ρ σ)⟩

/-- Commutative ring structure on `R ⧸ I` when `I` is a normal hyperideal (`γ*(0) ≤ I`), and
Corollary (Section 4, line 858): `R / ρ ≃+* R / ρ(0)` as commutative rings. -/
noncomputable def cor4_4_quotientRingEquiv (ρ : StronglyRegularRel R) :
    let _ : CommRing (R ⧸ ρ.zeroHyperideal) :=
      StronglyRegularRel.instCommRingQuotient
        (StronglyRegularRel.ofNormalHyperideal ρ.zeroHyperideal ρ.zeroHyperideal_isNormal)
    StronglyRegularRel.Quotient ρ ≃+* (R ⧸ ρ.zeroHyperideal) :=
  let _ : CommRing (R ⧸ ρ.zeroHyperideal) :=
    StronglyRegularRel.instCommRingQuotient
      (StronglyRegularRel.ofNormalHyperideal ρ.zeroHyperideal ρ.zeroHyperideal_isNormal)
  have hrel_iff : ∀ a b : R,
      ρ a b ↔ ρ.zeroHyperideal.toAddSubhypergroup.quotientRel a b := by
    intro a b
    rw [← StronglyRegularRel.ofNormalHyperideal_apply ρ.zeroHyperideal ρ.zeroHyperideal_isNormal,
      StronglyRegularRel.ofNormalHyperideal_zeroHyperideal]
  { toFun := _root_.Quotient.lift (Hyperideal.mkQ ρ.zeroHyperideal) fun _ _ h ↦
      _root_.Quotient.sound ((hrel_iff _ _).mp h)
    invFun := _root_.Quotient.lift (StronglyRegularRel.mk ρ) fun _ _ h ↦
      StronglyRegularRel.mk_eq_mk_iff.mpr ((hrel_iff _ _).mpr h)
    left_inv := StronglyRegularRel.ind fun _ ↦ rfl
    right_inv := _root_.Quotient.ind fun _ ↦ rfl
    map_mul' := StronglyRegularRel.ind₂ fun _ _ ↦ rfl
    map_add' := StronglyRegularRel.ind₂ fun a b ↦ by
      obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty a b
      have h1 : StronglyRegularRel.mk ρ a + StronglyRegularRel.mk ρ b =
          StronglyRegularRel.mk ρ z :=
        StronglyRegularRel.mk_add_eq_mk_of_mem ρ hz
      rw [h1]
      change Hyperideal.mkQ ρ.zeroHyperideal z =
        Hyperideal.mkQ ρ.zeroHyperideal a + Hyperideal.mkQ ρ.zeroHyperideal b
      symm
      exact StronglyRegularRel.mk_add_eq_mk_of_mem
        (StronglyRegularRel.ofNormalHyperideal ρ.zeroHyperideal ρ.zeroHyperideal_isNormal) hz }

/-- Definition (Section 4, line 901): A strongly regular relation `ρ` is prime if
`ρ(xy, 0) → ρ(x, 0) ∨ ρ(y, 0)`, and primitive if `ρ(xy, 0) → ¬ ρ(x, 0) → ∃ n, ρ(y^n, 0)`. -/
def IsPrimeRel (ρ : StronglyRegularRel R) : Prop :=
  ∀ x y : R, ρ (x * y) 0 → ρ x 0 ∨ ρ y 0

/-- Definition (Section 4, line 901): A strongly regular relation `ρ` is primitive if
`ρ(xy, 0) → ¬ ρ(x, 0) → ∃ n, ρ(y^n, 0)`. -/
def IsPrimitiveRel (ρ : StronglyRegularRel R) : Prop :=
  ∀ x y : R, ρ (x * y) 0 → ¬ ρ x 0 → ∃ n : ℕ, ρ (y ^ n) 0

/-- Section 4 (lines 918–919): For a proper strongly regular relation `ρ ≠ ⊤`, `ρ` is prime if
and only if `ρ(0)` is a prime hyperideal (equivalently `R / ρ` is an integral domain), `ρ` is
maximal if and only if `ρ(0)` is a maximal hyperideal, and if `ρ` is primitive then `√(ρ(0))` is
a prime hyperideal. -/
theorem prop4_6_prime_and_primitive_rel_iff (ρ : StronglyRegularRel R) :
    (ρ ≠ ⊤ → (IsPrimeRel ρ ↔ ρ.zeroHyperideal.IsPrime)) ∧
      (IsDomain (StronglyRegularRel.Quotient ρ) ↔ ρ.zeroHyperideal.IsPrime) ∧
      ((ρ ≠ ⊤ ∧ ∀ σ : StronglyRegularRel R, ρ < σ → σ = ⊤) ↔ ρ.zeroHyperideal.IsMaximal) ∧
      (ρ ≠ ⊤ → IsPrimitiveRel ρ → ρ.zeroHyperideal.radical.IsPrime) := by
  have h0_iff : ∀ x : R, ρ x 0 ↔ x ∈ ρ.zeroHyperideal := fun x ↦
    ⟨fun h ↦ ρ.symm h, fun h ↦ ρ.symm h⟩
  have htop_iff : ρ ≠ ⊤ ↔ ρ.zeroHyperideal ≠ ⊤ := by
    rw [ne_eq, ne_eq, not_iff_not]
    let iso := thm4_3_stronglyRegularRelOrderIso R
    refine ⟨fun h ↦ by subst h; ext x; simp, fun h ↦ ?_⟩
    apply iso.injective
    have htop0 : (⊤ : Hyperideal R) = (⊤ : StronglyRegularRel R).zeroHyperideal := by
      ext x; simp
    exact Subtype.ext (h.trans htop0)
  have hprime_of_ne : ρ ≠ ⊤ → (IsPrimeRel ρ ↔ ρ.zeroHyperideal.IsPrime) := by
    intro hne
    rw [Hyperideal.isPrime_iff_mem_mul]
    refine ⟨fun hp ↦ ⟨htop_iff.mp hne, fun a b hab ↦ ?_⟩, fun ⟨_, hmul⟩ x y hxy ↦ ?_⟩
    · rcases hp a b ((h0_iff _).mpr hab) with ha | hb
      · exact Or.inl ((h0_iff a).mp ha)
      · exact Or.inr ((h0_iff b).mp hb)
    · rcases hmul x y ((h0_iff _).mp hxy) with hx | hy
      · exact Or.inl ((h0_iff x).mpr hx)
      · exact Or.inr ((h0_iff y).mpr hy)
  refine ⟨hprime_of_ne, ⟨fun hdom ↦ ?_, fun hP ↦ ?_⟩, ?_, fun hne hprim ↦ ?_⟩
  · have hne : ρ ≠ ⊤ := by
      intro htop
      have := hdom.toNontrivial
      apply zero_ne_one (α := StronglyRegularRel.Quotient ρ)
      change StronglyRegularRel.mk ρ 0 = StronglyRegularRel.mk ρ 1
      rw [StronglyRegularRel.mk_eq_mk_iff, htop]
      trivial
    refine (hprime_of_ne hne).mp fun x y hxy ↦ ?_
    have hmul0 : StronglyRegularRel.mk ρ x * StronglyRegularRel.mk ρ y = 0 := by
      rw [← StronglyRegularRel.mk_mul]
      exact StronglyRegularRel.mk_eq_mk_iff.mpr hxy
    rcases mul_eq_zero.mp hmul0 with hx0 | hy0
    · exact Or.inl (StronglyRegularRel.mk_eq_mk_iff.mp hx0)
    · exact Or.inr (StronglyRegularRel.mk_eq_mk_iff.mp hy0)
  · have hne : ρ ≠ ⊤ := htop_iff.mpr hP.1
    have hp := (hprime_of_ne hne).mpr hP
    have hnt : Nontrivial (StronglyRegularRel.Quotient ρ) :=
      ⟨⟨0, 1, fun h01 ↦ hP.1 (Hyperideal.eq_top_iff_one_mem.mpr
        ((h0_iff 1).mp (StronglyRegularRel.mk_eq_mk_iff.mp h01.symm)))⟩⟩
    have hnozd : NoZeroDivisors (StronglyRegularRel.Quotient ρ) := ⟨fun {a b} hab ↦ by
      revert hab
      refine StronglyRegularRel.ind₂ (fun x y hxy ↦ ?_) a b
      change StronglyRegularRel.mk ρ (x * y) = StronglyRegularRel.mk ρ 0 at hxy
      rcases hp x y (StronglyRegularRel.mk_eq_mk_iff.mp hxy) with hx | hy
      · exact Or.inl (StronglyRegularRel.mk_eq_mk_iff.mpr hx)
      · exact Or.inr (StronglyRegularRel.mk_eq_mk_iff.mpr hy)⟩
    exact @NoZeroDivisors.to_isDomain _ _ hnt hnozd
  · let iso := thm4_3_stronglyRegularRelOrderIso R
    have htop_val : (iso ⊤).1 = ⊤ := by
      change (⊤ : StronglyRegularRel R).zeroHyperideal = ⊤
      ext x; simp
    refine ⟨fun hmax ↦ ⟨htop_iff.mp hmax.1, fun J hJ ↦ ?_⟩,
      fun hmax ↦ ⟨htop_iff.mpr hmax.1, fun σ hσ ↦ ?_⟩⟩
    · have hJ_norm : gammaStarZero R ≤ J :=
        le_trans (Hyperideal.isNormal_iff_gammaStarZero_le.mp ρ.zeroHyperideal_isNormal) hJ.le
      have hσ_gt : ρ < iso.symm ⟨J, hJ_norm⟩ := by
        rw [← iso.lt_iff_lt, iso.apply_symm_apply]
        exact hJ
      have hσ_top := hmax.2 _ hσ_gt
      have hval := congrArg (fun τ ↦ (iso τ).1) hσ_top
      rw [iso.apply_symm_apply, htop_val] at hval
      exact hval
    · have hJ_gt : ρ.zeroHyperideal < σ.zeroHyperideal := iso.lt_iff_lt.mpr hσ
      have hJ_top := hmax.2 _ hJ_gt
      apply iso.injective
      apply Subtype.ext
      exact hJ_top.trans htop_val.symm
  · rw [Hyperideal.isPrime_iff_mem_mul]
    refine ⟨fun htop ↦ ?_, fun a b (hab : a * b ∈ ρ.zeroHyperideal.radical) ↦ ?_⟩
    · have h1 : (1 : R) ∈ ρ.zeroHyperideal.radical := htop ▸ trivial
      rcases Hyperideal.mem_radical_iff.mp h1 with ⟨n, hn⟩
      rw [one_pow] at hn
      exact htop_iff.mp hne (Hyperideal.eq_top_iff_one_mem.mpr hn)
    · rcases Hyperideal.mem_radical_iff.mp hab with ⟨n, habn⟩
      rw [mul_pow] at habn
      by_cases ha : a ∈ ρ.zeroHyperideal.radical
      · exact Or.inl ha
      · right
        have han_not : a ^ n ∉ ρ.zeroHyperideal := fun han ↦ ha ⟨n, han⟩
        obtain ⟨m, hbm⟩ := hprim (a ^ n) (b ^ n)
          ((h0_iff _).mpr habn) (fun h ↦ han_not ((h0_iff _).mp h))
        exact ⟨n * m, by rw [pow_mul]; exact (h0_iff _).mp hbm⟩

end StronglyRegularAndFundamental

section EightElementExample

/-- Carrier `{0, 1, a, b, c, d, e, f}` of the 8-element Krasner hyperring in Section 4
(lines 927–966), encoded via `0 ↦ 0, 1 ↦ 1, a ↦ 2, b ↦ 3, c ↦ 4, d ↦ 5, e ↦ 6, f ↦ 7`. -/
@[ext] structure Ex8 where
  /-- Underlying index in `Fin 8`. -/
  val : Fin 8
  deriving DecidableEq

instance instFintypeEx8 : Fintype Ex8 :=
  Fintype.ofEquiv (Fin 8) ⟨Ex8.mk, Ex8.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Negation table on `Fin 8` for `Ex8`. -/
def ex8NegFin : Fin 8 → Fin 8
  | 0 => 0
  | 1 => 6
  | 2 => 2
  | 3 => 7
  | 4 => 4
  | 5 => 5
  | 6 => 1
  | 7 => 3

/-- Hyperaddition table on `Fin 8` for `Ex8` (Section 4, Table 1, line 931). -/
def ex8AddFin (x y : Fin 8) : Finset (Fin 8) :=
  match x, y with
  | 0, y => {y}
  | x, 0 => {x}
  | 1, 1 => {2, 5}
  | 1, 2 | 2, 1 => {3, 6}
  | 1, 3 | 3, 1 => {4}
  | 1, 4 | 4, 1 => {1, 7}
  | 1, 5 | 5, 1 => {6}
  | 1, 6 | 6, 1 => {0, 4}
  | 1, 7 | 7, 1 => {2}
  | 2, 2 => {0, 4}
  | 2, 3 | 3, 2 => {1}
  | 2, 4 | 4, 2 => {2, 5}
  | 2, 5 | 5, 2 => {4}
  | 2, 6 | 6, 2 => {1, 7}
  | 2, 7 | 7, 2 => {6}
  | 3, 3 => {5}
  | 3, 4 | 4, 3 => {6}
  | 3, 5 | 5, 3 => {7}
  | 3, 6 | 6, 3 => {2}
  | 3, 7 | 7, 3 => {0}
  | 4, 4 => {0, 4}
  | 4, 5 | 5, 4 => {2}
  | 4, 6 | 6, 4 => {3, 6}
  | 4, 7 | 7, 4 => {1}
  | 5, 5 => {0}
  | 5, 6 | 6, 5 => {1}
  | 5, 7 | 7, 5 => {3}
  | 6, 6 => {2, 5}
  | 6, 7 | 7, 6 => {4}
  | 7, 7 => {5}
  | _, _ => ∅

/-- Multiplication table on `Fin 8` for `Ex8` (Section 4, Table 2, line 944). -/
def ex8MulFin (x y : Fin 8) : Fin 8 :=
  match x, y with
  | 0, _ | _, 0 => 0
  | 1, y => y
  | x, 1 => x
  | 2, 2 => 4
  | 2, 3 | 3, 2 => 5
  | 2, 4 | 4, 2 => 4
  | 2, 5 | 5, 2 => 0
  | 2, 6 | 6, 2 => 2
  | 2, 7 | 7, 2 => 5
  | 3, 3 => 7
  | 3, 4 | 4, 3 => 0
  | 3, 5 | 5, 3 => 5
  | 3, 6 | 6, 3 => 7
  | 3, 7 | 7, 3 => 3
  | 4, 4 => 4
  | 4, 5 | 5, 4 => 0
  | 4, 6 | 6, 4 => 4
  | 4, 7 | 7, 4 => 0
  | 5, 5 => 0
  | 5, 6 | 6, 5 => 5
  | 5, 7 | 7, 5 => 5
  | 6, 6 => 1
  | 6, 7 | 7, 6 => 3
  | 7, 7 => 7
  | _, _ => 0

instance instZeroEx8 : Zero Ex8 := ⟨⟨0⟩⟩
instance instOneEx8 : One Ex8 := ⟨⟨1⟩⟩
instance instNegEx8 : Neg Ex8 := ⟨fun x ↦ ⟨ex8NegFin x.val⟩⟩
instance instMulEx8 : Mul Ex8 := ⟨fun x y ↦ ⟨ex8MulFin x.val y.val⟩⟩
instance instHyperAddEx8 : HyperAdd Ex8 :=
  ⟨fun x y ↦ {z : Ex8 | z.val ∈ ex8AddFin x.val y.val}⟩

theorem ex8_hadd_nonempty (a b : Ex8) : (HyperAdd.hadd a b).Nonempty := by
  change ∃ z : Ex8, z.val ∈ ex8AddFin a.val b.val
  revert a b; decide

theorem ex8_hadd_assoc (a b c : Ex8) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  ext z
  simp only [mem_haddRight_iff, mem_haddLeft_iff]
  change (∃ u : Ex8, u.val ∈ ex8AddFin a.val b.val ∧ z.val ∈ ex8AddFin u.val c.val) ↔
    (∃ v : Ex8, v.val ∈ ex8AddFin b.val c.val ∧ z.val ∈ ex8AddFin a.val v.val)
  revert a b c z; decide

theorem ex8_zero_hadd (a : Ex8) : HyperAdd.hadd (0 : Ex8) a = {a} := by
  ext z
  change z.val ∈ ex8AddFin 0 a.val ↔ z = a
  revert a z; decide

theorem ex8_hadd_zero (a : Ex8) : HyperAdd.hadd a (0 : Ex8) = {a} := by
  ext z
  change z.val ∈ ex8AddFin a.val 0 ↔ z = a
  revert a z; decide

theorem ex8_mem_hadd_rev {a b c : Ex8} (h : c ∈ HyperAdd.hadd a b) :
    a ∈ HyperAdd.hadd c (-b) ∧ b ∈ HyperAdd.hadd (-a) c := by
  change c.val ∈ ex8AddFin a.val b.val at h
  change a.val ∈ ex8AddFin c.val (ex8NegFin b.val) ∧ b.val ∈ ex8AddFin (ex8NegFin a.val) c.val
  revert a b c; decide

theorem ex8_hadd_comm (a b : Ex8) : HyperAdd.hadd a b = HyperAdd.hadd b a := by
  ext z
  change z.val ∈ ex8AddFin a.val b.val ↔ z.val ∈ ex8AddFin b.val a.val
  revert a b z; decide

theorem ex8_mul_assoc (a b c : Ex8) : a * b * c = a * (b * c) := by
  apply Ex8.ext
  change ex8MulFin (ex8MulFin a.val b.val) c.val = ex8MulFin a.val (ex8MulFin b.val c.val)
  revert a b c; decide

theorem ex8_zero_mul (a : Ex8) : (0 : Ex8) * a = 0 := by
  apply Ex8.ext; change ex8MulFin 0 a.val = 0; revert a; decide

theorem ex8_mul_zero (a : Ex8) : a * (0 : Ex8) = 0 := by
  apply Ex8.ext; change ex8MulFin a.val 0 = 0; revert a; decide

theorem ex8_one_mul (a : Ex8) : (1 : Ex8) * a = a := by
  apply Ex8.ext; change ex8MulFin 1 a.val = a.val; revert a; decide

theorem ex8_mul_one (a : Ex8) : a * (1 : Ex8) = a := by
  apply Ex8.ext; change ex8MulFin a.val 1 = a.val; revert a; decide

theorem ex8_mul_hadd (x y z : Ex8) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  ext w
  simp only [Set.mem_image]
  change (∃ v : Ex8, v.val ∈ ex8AddFin y.val z.val ∧
      (⟨ex8MulFin x.val v.val⟩ : Ex8) = w) ↔
    w.val ∈ ex8AddFin (ex8MulFin x.val y.val) (ex8MulFin x.val z.val)
  revert x y z w; decide

theorem ex8_hadd_mul (x y z : Ex8) :
    (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) := by
  ext w
  simp only [Set.mem_image]
  change (∃ v : Ex8, v.val ∈ ex8AddFin x.val y.val ∧
      (⟨ex8MulFin v.val z.val⟩ : Ex8) = w) ↔
    w.val ∈ ex8AddFin (ex8MulFin x.val z.val) (ex8MulFin y.val z.val)
  revert x y z w; decide

theorem ex8_mul_comm (a b : Ex8) : a * b = b * a := by
  apply Ex8.ext; change ex8MulFin a.val b.val = ex8MulFin b.val a.val; revert a b; decide

instance instCommKrasnerHyperringEx8 : CommKrasnerHyperring Ex8 where
  hadd_nonempty := ex8_hadd_nonempty
  hadd_assoc := ex8_hadd_assoc
  zero_hadd := ex8_zero_hadd
  hadd_zero := ex8_hadd_zero
  mem_hadd_rev := ex8_mem_hadd_rev
  hadd_comm := ex8_hadd_comm
  mul_assoc := ex8_mul_assoc
  zero_mul := ex8_zero_mul
  mul_zero := ex8_mul_zero
  one_mul := ex8_one_mul
  mul_one := ex8_mul_one
  mul_hadd := ex8_mul_hadd
  hadd_mul := ex8_hadd_mul
  mul_comm := ex8_mul_comm

theorem ex8GammaZero_hadd (x y z : Ex8)
    (hx : x.val = 0 ∨ x.val = 4) (hy : y.val = 0 ∨ y.val = 4) (hz : z.val ∈ ex8AddFin x.val y.val) :
    z.val = 0 ∨ z.val = 4 := by
  revert x y z; decide

theorem ex8GammaZero_neg (x : Ex8) (hx : x.val = 0 ∨ x.val = 4) :
    ex8NegFin x.val = 0 ∨ ex8NegFin x.val = 4 := by
  revert x; decide

theorem ex8GammaZero_mul_left (r x : Ex8) (hx : x.val = 0 ∨ x.val = 4) :
    ex8MulFin r.val x.val = 0 ∨ ex8MulFin r.val x.val = 4 := by
  revert r x; decide

theorem ex8GammaZero_mul_right (x r : Ex8) (hx : x.val = 0 ∨ x.val = 4) :
    ex8MulFin x.val r.val = 0 ∨ ex8MulFin x.val r.val = 4 := by
  revert x r; decide

/-- Fundamental hyperideal `γ*(0) = {0, c}` of `Ex8` (Section 4, line 957). -/
def ex8GammaZero : Hyperideal Ex8 where
  carrier := {x : Ex8 | x.val = 0 ∨ x.val = 4}
  zero_mem' := Or.inl rfl
  hadd_subset' {x y} hx hy z hz := ex8GammaZero_hadd x y z hx hy hz
  neg_mem' {x} hx := ex8GammaZero_neg x hx
  mul_left_mem' r {x} hx := ex8GammaZero_mul_left r x hx
  mul_right_mem' {x} r hx := ex8GammaZero_mul_right x r hx

theorem ex8RadGammaZero_hadd (x y z : Ex8)
    (hx : x.val = 0 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 5)
    (hy : y.val = 0 ∨ y.val = 2 ∨ y.val = 4 ∨ y.val = 5)
    (hz : z.val ∈ ex8AddFin x.val y.val) :
    z.val = 0 ∨ z.val = 2 ∨ z.val = 4 ∨ z.val = 5 := by
  revert x y z; decide

theorem ex8RadGammaZero_neg (x : Ex8)
    (hx : x.val = 0 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 5) :
    ex8NegFin x.val = 0 ∨ ex8NegFin x.val = 2 ∨ ex8NegFin x.val = 4 ∨ ex8NegFin x.val = 5 := by
  revert x; decide

theorem ex8RadGammaZero_mul_left (r x : Ex8)
    (hx : x.val = 0 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 5) :
    ex8MulFin r.val x.val = 0 ∨ ex8MulFin r.val x.val = 2 ∨
      ex8MulFin r.val x.val = 4 ∨ ex8MulFin r.val x.val = 5 := by
  revert r x; decide

theorem ex8RadGammaZero_mul_right (x r : Ex8)
    (hx : x.val = 0 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 5) :
    ex8MulFin x.val r.val = 0 ∨ ex8MulFin x.val r.val = 2 ∨
      ex8MulFin x.val r.val = 4 ∨ ex8MulFin x.val r.val = 5 := by
  revert x r; decide

/-- Radical hyperideal `√(γ*(0)) = {0, a, c, d}` of `Ex8` (Section 4, line 959). -/
def ex8RadGammaZero : Hyperideal Ex8 where
  carrier := {x : Ex8 | x.val = 0 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 5}
  zero_mem' := Or.inl rfl
  hadd_subset' {x y} hx hy z hz := ex8RadGammaZero_hadd x y z hx hy hz
  neg_mem' {x} hx := ex8RadGammaZero_neg x hx
  mul_left_mem' r {x} hx := ex8RadGammaZero_mul_left r x hx
  mul_right_mem' {x} r hx := ex8RadGammaZero_mul_right x r hx

theorem ex8MaxNonNormal_hadd (x y z : Ex8)
    (hx : x.val = 0 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 7)
    (hy : y.val = 0 ∨ y.val = 3 ∨ y.val = 5 ∨ y.val = 7)
    (hz : z.val ∈ ex8AddFin x.val y.val) :
    z.val = 0 ∨ z.val = 3 ∨ z.val = 5 ∨ z.val = 7 := by
  revert x y z; decide

theorem ex8MaxNonNormal_neg (x : Ex8)
    (hx : x.val = 0 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 7) :
    ex8NegFin x.val = 0 ∨ ex8NegFin x.val = 3 ∨ ex8NegFin x.val = 5 ∨ ex8NegFin x.val = 7 := by
  revert x; decide

theorem ex8MaxNonNormal_mul_left (r x : Ex8)
    (hx : x.val = 0 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 7) :
    ex8MulFin r.val x.val = 0 ∨ ex8MulFin r.val x.val = 3 ∨
      ex8MulFin r.val x.val = 5 ∨ ex8MulFin r.val x.val = 7 := by
  revert r x; decide

theorem ex8MaxNonNormal_mul_right (x r : Ex8)
    (hx : x.val = 0 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 7) :
    ex8MulFin x.val r.val = 0 ∨ ex8MulFin x.val r.val = 3 ∨
      ex8MulFin x.val r.val = 5 ∨ ex8MulFin x.val r.val = 7 := by
  revert x r; decide

/-- Non-normal maximal hyperideal `M = {0, b, d, f}` of `Ex8` (Section 4, line 964). -/
def ex8MaxNonNormal : Hyperideal Ex8 where
  carrier := {x : Ex8 | x.val = 0 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 7}
  zero_mem' := Or.inl rfl
  hadd_subset' {x y} hx hy z hz := ex8MaxNonNormal_hadd x y z hx hy hz
  neg_mem' {x} hx := ex8MaxNonNormal_neg x hx
  mul_left_mem' r {x} hx := ex8MaxNonNormal_mul_left r x hx
  mul_right_mem' {x} r hx := ex8MaxNonNormal_mul_right x r hx

theorem ex8IdealZeroD_hadd (x y z : Ex8)
    (hx : x.val = 0 ∨ x.val = 5) (hy : y.val = 0 ∨ y.val = 5) (hz : z.val ∈ ex8AddFin x.val y.val) :
    z.val = 0 ∨ z.val = 5 := by
  revert x y z; decide

theorem ex8IdealZeroD_neg (x : Ex8) (hx : x.val = 0 ∨ x.val = 5) :
    ex8NegFin x.val = 0 ∨ ex8NegFin x.val = 5 := by
  revert x; decide

theorem ex8IdealZeroD_mul_left (r x : Ex8) (hx : x.val = 0 ∨ x.val = 5) :
    ex8MulFin r.val x.val = 0 ∨ ex8MulFin r.val x.val = 5 := by
  revert r x; decide

theorem ex8IdealZeroD_mul_right (x r : Ex8) (hx : x.val = 0 ∨ x.val = 5) :
    ex8MulFin x.val r.val = 0 ∨ ex8MulFin x.val r.val = 5 := by
  revert x r; decide

/-- Non-prime, non-normal hyperideal `I = {0, d}` of `Ex8` (Section 4, line 964). -/
def ex8IdealZeroD : Hyperideal Ex8 where
  carrier := {x : Ex8 | x.val = 0 ∨ x.val = 5}
  zero_mem' := Or.inl rfl
  hadd_subset' {x y} hx hy z hz := ex8IdealZeroD_hadd x y z hx hy hz
  neg_mem' {x} hx := ex8IdealZeroD_neg x hx
  mul_left_mem' r {x} hx := ex8IdealZeroD_mul_left r x hx
  mul_right_mem' {x} r hx := ex8IdealZeroD_mul_right x r hx

theorem gammaStarZero_ex8 : gammaStarZero Ex8 = ex8GammaZero := by
  refine le_antisymm ?_ ?_
  · rw [← Hyperideal.isNormal_iff_gammaStarZero_le, Hyperideal.isNormal_iff_hadd_neg_subset]
    intro x z hz
    change z.val ∈ ex8AddFin x.val (ex8NegFin x.val) at hz
    change z.val = 0 ∨ z.val = 4
    revert x z; decide
  · rintro ⟨v⟩ (rfl | rfl)
    · exact (gammaStarZero Ex8).zero_mem
    · refine mem_gammaStarZero_iff_exists_haddList.mpr ⟨[⟨1⟩, ⟨6⟩], ?_, ?_⟩
      · rw [Polygroup.haddList_cons, haddList_singleton, haddLeft_singleton]
        change (0 : Fin 8) ∈ ex8AddFin 1 6; decide
      · rw [Polygroup.haddList_cons, haddList_singleton, haddLeft_singleton]
        change (4 : Fin 8) ∈ ex8AddFin 1 6; decide

theorem ex8RadGammaZero_eq_radical :
    ex8RadGammaZero = (gammaStarZero Ex8).radical := by
  rw [gammaStarZero_ex8]
  ext ⟨v⟩
  refine ⟨fun hv ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨1, by change (0 : Fin 8) = 0 ∨ (0 : Fin 8) = 4; decide⟩
    · exact ⟨2, by change (ex8MulFin 2 (ex8MulFin 2 1)) = 0 ∨
        (ex8MulFin 2 (ex8MulFin 2 1)) = 4; decide⟩
    · exact ⟨1, by change (4 : Fin 8) = 0 ∨ (4 : Fin 8) = 4; decide⟩
    · exact ⟨2, by change (ex8MulFin 5 (ex8MulFin 5 1)) = 0 ∨
        (ex8MulFin 5 (ex8MulFin 5 1)) = 4; decide⟩
  · have hstep : ∀ k : ℕ, ((⟨v⟩ : Ex8) ^ k).val = 0 ∨ ((⟨v⟩ : Ex8) ^ k).val = 4 →
        v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 5 := by
      intro k hk
      rcases v with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hn⟩
      · exact Or.inl rfl
      · exfalso
        change ((⟨1⟩ : Ex8) ^ k).val = 0 ∨ ((⟨1⟩ : Ex8) ^ k).val = 4 at hk
        have h1pow : ∀ m : ℕ, ((⟨1⟩ : Ex8) ^ m).val = 1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            change ex8MulFin ((⟨1⟩ : Ex8) ^ m).val 1 = 1
            rw [ih]; rfl
        rw [h1pow k] at hk; revert hk; decide
      · exact Or.inr (Or.inl rfl)
      · exfalso
        change ((⟨3⟩ : Ex8) ^ k).val = 0 ∨ ((⟨3⟩ : Ex8) ^ k).val = 4 at hk
        have h3pow : ∀ m : ℕ,
            ((⟨3⟩ : Ex8) ^ m).val = 1 ∨ ((⟨3⟩ : Ex8) ^ m).val = 3 ∨
              ((⟨3⟩ : Ex8) ^ m).val = 7 := by
          intro m; induction m with
          | zero => exact Or.inl rfl
          | succ m ih =>
            change ex8MulFin ((⟨3⟩ : Ex8) ^ m).val 3 = 1 ∨
              ex8MulFin ((⟨3⟩ : Ex8) ^ m).val 3 = 3 ∨
              ex8MulFin ((⟨3⟩ : Ex8) ^ m).val 3 = 7
            rcases ih with h | h | h <;> rw [h] <;> decide
        rcases h3pow k with h | h | h <;> rw [h] at hk <;> revert hk <;> decide
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exfalso
        change ((⟨6⟩ : Ex8) ^ k).val = 0 ∨ ((⟨6⟩ : Ex8) ^ k).val = 4 at hk
        have h6pow : ∀ m : ℕ,
            ((⟨6⟩ : Ex8) ^ m).val = 1 ∨ ((⟨6⟩ : Ex8) ^ m).val = 6 := by
          intro m; induction m with
          | zero => exact Or.inl rfl
          | succ m ih =>
            change ex8MulFin ((⟨6⟩ : Ex8) ^ m).val 6 = 1 ∨
              ex8MulFin ((⟨6⟩ : Ex8) ^ m).val 6 = 6
            rcases ih with h | h <;> rw [h] <;> decide
        rcases h6pow k with h | h <;> rw [h] at hk <;> revert hk <;> decide
      · exfalso
        change ((⟨7⟩ : Ex8) ^ k).val = 0 ∨ ((⟨7⟩ : Ex8) ^ k).val = 4 at hk
        have h7pow : ∀ m : ℕ,
            ((⟨7⟩ : Ex8) ^ m).val = 1 ∨ ((⟨7⟩ : Ex8) ^ m).val = 7 := by
          intro m; induction m with
          | zero => exact Or.inl rfl
          | succ m ih =>
            change ex8MulFin ((⟨7⟩ : Ex8) ^ m).val 7 = 1 ∨
              ex8MulFin ((⟨7⟩ : Ex8) ^ m).val 7 = 7
            rcases ih with h | h <;> rw [h] <;> decide
        rcases h7pow k with h | h <;> rw [h] at hk <;> revert hk <;> decide
      · omega
    exact hstep n hn

/-- Quotient projection `Ex8 → ZMod 4` identifying `{0,c} ↦ 0, {1,f} ↦ 1, {a,d} ↦ 2, {b,e} ↦ 3`. -/
def ex8ToZMod4 (x : Ex8) : ZMod 4 :=
  match x.val with
  | 0 | 4 => 0
  | 1 | 7 => 1
  | 2 | 5 => 2
  | 3 | 6 => 3
  | _ => 0

theorem ex8_gammaStar_iff_zmod4 (x y : Ex8) :
    gammaStar Ex8 x y ↔ ex8ToZMod4 x = ex8ToZMod4 y := by
  have hnorm : gammaStar Ex8 =
      StronglyRegularRel.ofNormalHyperideal (gammaStarZero Ex8)
        (gammaStar Ex8).zeroHyperideal_isNormal :=
    (StronglyRegularRel.ofNormalHyperideal_zeroHyperideal (gammaStar Ex8)).symm
  rw [hnorm, StronglyRegularRel.ofNormalHyperideal_apply (gammaStarZero Ex8)
      (gammaStar Ex8).zeroHyperideal_isNormal x y,
    AddSubhypergroup.quotientRel_iff_mem_haddRight, mem_haddRight_iff, gammaStarZero_ex8]
  change (∃ a : Ex8, (a.val = 0 ∨ a.val = 4) ∧ x.val ∈ ex8AddFin a.val y.val) ↔
    ex8ToZMod4 x = ex8ToZMod4 y
  revert x y; decide

theorem ex8_fundamentalRing_equiv_zmod4 :
    Nonempty (FundamentalRing Ex8 ≃+* ZMod 4) := by
  let toFun : FundamentalRing Ex8 → ZMod 4 :=
    _root_.Quotient.lift ex8ToZMod4 fun x y hxy ↦
      (ex8_gammaStar_iff_zmod4 x y).mp hxy
  let invFun : ZMod 4 → FundamentalRing Ex8 := fun z ↦
    match z with
    | ⟨0, _⟩ => FundamentalRing.mk ⟨0⟩
    | ⟨1, _⟩ => FundamentalRing.mk ⟨1⟩
    | ⟨2, _⟩ => FundamentalRing.mk ⟨2⟩
    | ⟨3, _⟩ => FundamentalRing.mk ⟨3⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := FundamentalRing.ind fun x ↦ by
      rcases x with ⟨v⟩
      fin_cases v <;>
        (change FundamentalRing.mk _ = FundamentalRing.mk _;
         rw [FundamentalRing.mk_eq_mk_iff, ex8_gammaStar_iff_zmod4];
         decide)
    right_inv := fun z ↦ by
      fin_cases z <;> rfl
    map_mul' := FundamentalRing.ind₂ (P := fun q₁ q₂ ↦ toFun (q₁ * q₂) = toFun q₁ * toFun q₂)
      fun x y ↦ by
        change ex8ToZMod4 ⟨ex8MulFin x.val y.val⟩ = ex8ToZMod4 x * ex8ToZMod4 y
        revert x y; decide
    map_add' := FundamentalRing.ind₂ (P := fun q₁ q₂ ↦ toFun (q₁ + q₂) = toFun q₁ + toFun q₂)
      fun x y ↦ by
        obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x y
        rw [FundamentalRing.mk_add_eq_mk_of_mem hz]
        change ex8ToZMod4 z = ex8ToZMod4 x + ex8ToZMod4 y
        change z.val ∈ ex8AddFin x.val y.val at hz
        revert x y z; decide
  }⟩

/-- Quotient projection `Ex8 → ZMod 2` identifying `{0,a,c,d} ↦ 0` and `{1,b,e,f} ↦ 1`. -/
def ex8ToZMod2 (x : Ex8) : ZMod 2 :=
  match x.val with
  | 0 | 2 | 4 | 5 => 0
  | 1 | 3 | 6 | 7 => 1
  | _ => 0

theorem ex8RadGammaZero_isNormal : ex8RadGammaZero.IsNormal :=
  Hyperideal.isNormal_iff_gammaStarZero_le.mpr (by
    rw [gammaStarZero_ex8]
    rintro ⟨v⟩ (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl)))

theorem ex8_radGammaZero_rel_iff_zmod2 (x y : Ex8) :
    ex8RadGammaZero.toAddSubhypergroup.quotientRel x y ↔
      ex8ToZMod2 x = ex8ToZMod2 y := by
  rw [AddSubhypergroup.quotientRel_iff_mem_haddRight, mem_haddRight_iff]
  change (∃ a : Ex8, (a.val = 0 ∨ a.val = 2 ∨ a.val = 4 ∨ a.val = 5) ∧
      x.val ∈ ex8AddFin a.val y.val) ↔
    ex8ToZMod2 x = ex8ToZMod2 y
  revert x y; decide

theorem ex8_quotient_radical_equiv_zmod2 :
    Nonempty (StronglyRegularRel.Quotient
      (StronglyRegularRel.ofNormalHyperideal ex8RadGammaZero ex8RadGammaZero_isNormal) ≃+*
      ZMod 2) := by
  let ρ := StronglyRegularRel.ofNormalHyperideal ex8RadGammaZero ex8RadGammaZero_isNormal
  let toFun : StronglyRegularRel.Quotient ρ → ZMod 2 :=
    _root_.Quotient.lift ex8ToZMod2 fun x y hxy ↦
      (ex8_radGammaZero_rel_iff_zmod2 x y).mp hxy
  let invFun : ZMod 2 → StronglyRegularRel.Quotient ρ := fun z ↦
    match z with
    | ⟨0, _⟩ => StronglyRegularRel.mk ρ ⟨0⟩
    | ⟨1, _⟩ => StronglyRegularRel.mk ρ ⟨1⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := StronglyRegularRel.ind fun x ↦ by
      rcases x with ⟨v⟩
      fin_cases v <;>
        (change StronglyRegularRel.mk ρ _ = StronglyRegularRel.mk ρ _;
         rw [StronglyRegularRel.mk_eq_mk_iff];
         exact (ex8_radGammaZero_rel_iff_zmod2 _ _).mpr (by decide))
    right_inv := fun z ↦ by
      fin_cases z <;> rfl
    map_mul' := StronglyRegularRel.ind₂ (P := fun q₁ q₂ ↦ toFun (q₁ * q₂) = toFun q₁ * toFun q₂)
      fun x y ↦ by
        change ex8ToZMod2 ⟨ex8MulFin x.val y.val⟩ = ex8ToZMod2 x * ex8ToZMod2 y
        revert x y; decide
    map_add' := StronglyRegularRel.ind₂ (P := fun q₁ q₂ ↦ toFun (q₁ + q₂) = toFun q₁ + toFun q₂)
      fun x y ↦ by
        obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty x y
        rw [StronglyRegularRel.mk_add_eq_mk_of_mem ρ hz]
        change ex8ToZMod2 z = ex8ToZMod2 x + ex8ToZMod2 y
        change z.val ∈ ex8AddFin x.val y.val at hz
        revert x y z; decide
  }⟩

theorem ex8MaxNonNormal_isMaximal_and_not_normal :
    ex8MaxNonNormal.IsMaximal ∧ ¬ ex8MaxNonNormal.IsNormal := by
  refine ⟨⟨fun htop ↦ by
      have h1 : (⟨1⟩ : Ex8) ∈ ex8MaxNonNormal := htop ▸ trivial
      change (1 : Fin 8) = 0 ∨ (1 : Fin 8) = 3 ∨ (1 : Fin 8) = 5 ∨ (1 : Fin 8) = 7 at h1
      omega, fun J hMJ ↦ ?_⟩, fun hnorm ↦ ?_⟩
  · obtain ⟨x, hxJ, hxM⟩ := IsConcreteLE.exists_of_lt hMJ
    have h1_in : (⟨1⟩ : Ex8) ∈ J := by
      rcases x with ⟨v⟩
      fin_cases v
      · exact absurd (Or.inl rfl) hxM
      · exact hxJ
      · have hadd : (⟨6⟩ : Ex8) ∈ HyperAdd.hadd (⟨2⟩ : Ex8) ⟨7⟩ := by
          change (6 : Fin 8) ∈ ex8AddFin 2 7; decide
        have h6J : (⟨6⟩ : Ex8) ∈ J :=
          J.hadd_subset hxJ (hMJ.le (Or.inr (Or.inr (Or.inr rfl)))) hadd
        have he2 : (⟨6⟩ : Ex8) * ⟨6⟩ = ⟨1⟩ := rfl
        exact he2 ▸ J.mul_right_mem ⟨6⟩ h6J
      · exact absurd (Or.inr (Or.inl rfl)) hxM
      · have hadd : (⟨1⟩ : Ex8) ∈ HyperAdd.hadd (⟨4⟩ : Ex8) ⟨7⟩ := by
          change (1 : Fin 8) ∈ ex8AddFin 4 7; decide
        exact J.hadd_subset hxJ (hMJ.le (Or.inr (Or.inr (Or.inr rfl)))) hadd
      · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hxM
      · have he2 : (⟨6⟩ : Ex8) * ⟨6⟩ = ⟨1⟩ := rfl
        exact he2 ▸ J.mul_right_mem ⟨6⟩ hxJ
      · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hxM
    exact Hyperideal.eq_top_iff_one_mem.mpr h1_in
  · have hc_le := Hyperideal.isNormal_iff_gammaStarZero_le.mp hnorm
    rw [gammaStarZero_ex8] at hc_le
    have hcM : (⟨4⟩ : Ex8) ∈ ex8MaxNonNormal := hc_le (Or.inr rfl)
    change (4 : Fin 8) = 0 ∨ (4 : Fin 8) = 3 ∨ (4 : Fin 8) = 5 ∨ (4 : Fin 8) = 7 at hcM
    omega

theorem ex8_spec_classification (P : Hyperideal Ex8) :
    P.IsPrime ↔ P = ex8MaxNonNormal ∨ P = ex8RadGammaZero := by
  refine ⟨fun hP ↦ ?_, fun h ↦ ?_⟩
  · rw [Hyperideal.isPrime_iff_mem_mul] at hP
    rcases hP with ⟨hP_top, hmul⟩
    have h0 : (⟨0⟩ : Ex8) ∈ P := P.zero_mem
    have h5 : (⟨5⟩ : Ex8) ∈ P := by
      have hd2 : (⟨5⟩ : Ex8) * ⟨5⟩ ∈ P := by
        change (⟨0⟩ : Ex8) ∈ P; exact h0
      exact (hmul ⟨5⟩ ⟨5⟩ hd2).elim id id
    have h1_not : (⟨1⟩ : Ex8) ∉ P := fun h1 ↦ hP_top (Hyperideal.eq_top_iff_one_mem.mpr h1)
    have h6_not : (⟨6⟩ : Ex8) ∉ P := fun h6 ↦ h1_not (by
      have he2 : (⟨6⟩ : Ex8) * ⟨6⟩ ∈ P := P.mul_right_mem ⟨6⟩ h6
      exact he2)
    have h24_iff : (⟨2⟩ : Ex8) ∈ P ↔ (⟨4⟩ : Ex8) ∈ P := by
      refine ⟨fun h2 ↦ ?_, fun h4 ↦ ?_⟩
      · have ha2 : (⟨2⟩ : Ex8) * ⟨2⟩ ∈ P := P.mul_right_mem ⟨2⟩ h2
        exact ha2
      · have ha2 : (⟨2⟩ : Ex8) * ⟨2⟩ ∈ P := h4
        exact (hmul ⟨2⟩ ⟨2⟩ ha2).elim id id
    have h37_iff : (⟨3⟩ : Ex8) ∈ P ↔ (⟨7⟩ : Ex8) ∈ P := by
      refine ⟨fun h3 ↦ ?_, fun h7 ↦ ?_⟩
      · have hb2 : (⟨3⟩ : Ex8) * ⟨3⟩ ∈ P := P.mul_right_mem ⟨3⟩ h3
        exact hb2
      · have hb2 : (⟨3⟩ : Ex8) * ⟨3⟩ ∈ P := h7
        exact (hmul ⟨3⟩ ⟨3⟩ hb2).elim id id
    have h2_or_3 : (⟨2⟩ : Ex8) ∈ P ∨ (⟨3⟩ : Ex8) ∈ P := by
      have hab : (⟨2⟩ : Ex8) * ⟨3⟩ ∈ P := by
        change (⟨5⟩ : Ex8) ∈ P; exact h5
      exact hmul ⟨2⟩ ⟨3⟩ hab
    have hnot_both : ¬ ((⟨2⟩ : Ex8) ∈ P ∧ (⟨3⟩ : Ex8) ∈ P) := by
      rintro ⟨h2, h3⟩
      have h1_in : (⟨1⟩ : Ex8) ∈ HyperAdd.hadd (⟨2⟩ : Ex8) ⟨3⟩ := by
        change (1 : Fin 8) ∈ ex8AddFin 2 3; decide
      exact h1_not (P.hadd_subset h2 h3 h1_in)
    rcases h2_or_3 with h2 | h3
    · right
      have h3_not : (⟨3⟩ : Ex8) ∉ P := fun h3 ↦ hnot_both ⟨h2, h3⟩
      have h7_not : (⟨7⟩ : Ex8) ∉ P := fun h7 ↦ h3_not (h37_iff.mpr h7)
      ext ⟨v⟩
      fin_cases v <;>
        simp [ex8RadGammaZero, h0, h1_not, h2, h3_not, h24_iff.mp h2, h5, h6_not, h7_not]
    · left
      have h2_not : (⟨2⟩ : Ex8) ∉ P := fun h2 ↦ hnot_both ⟨h2, h3⟩
      have h4_not : (⟨4⟩ : Ex8) ∉ P := fun h4 ↦ h2_not (h24_iff.mpr h4)
      ext ⟨v⟩
      fin_cases v <;>
        simp [ex8MaxNonNormal, h0, h1_not, h2_not, h3, h4_not, h5, h6_not, h37_iff.mp h3]
  · rcases h with rfl | rfl
    · exact ex8MaxNonNormal_isMaximal_and_not_normal.1.isPrime
    · have hrad_max : ex8RadGammaZero.IsMaximal := by
        refine ⟨fun htop ↦ by
            have h1 : (⟨1⟩ : Ex8) ∈ ex8RadGammaZero := htop ▸ trivial
            change (1 : Fin 8) = 0 ∨ (1 : Fin 8) = 2 ∨ (1 : Fin 8) = 4 ∨ (1 : Fin 8) = 5 at h1
            omega, fun J hRJ ↦ ?_⟩
        obtain ⟨x, hxJ, hxR⟩ := IsConcreteLE.exists_of_lt hRJ
        have h1_in : (⟨1⟩ : Ex8) ∈ J := by
          rcases x with ⟨v⟩
          fin_cases v
          · exact absurd (Or.inl rfl) hxR
          · exact hxJ
          · exact absurd (Or.inr (Or.inl rfl)) hxR
          · have hadd : (⟨1⟩ : Ex8) ∈ HyperAdd.hadd (⟨2⟩ : Ex8) ⟨3⟩ := by
              change (1 : Fin 8) ∈ ex8AddFin 2 3; decide
            exact J.hadd_subset (hRJ.le (Or.inr (Or.inl rfl))) hxJ hadd
          · exact absurd (Or.inr (Or.inr (Or.inl rfl))) hxR
          · exact absurd (Or.inr (Or.inr (Or.inr rfl))) hxR
          · have he2 : (⟨6⟩ : Ex8) * ⟨6⟩ = ⟨1⟩ := rfl
            exact he2 ▸ J.mul_right_mem ⟨6⟩ hxJ
          · have hadd : (⟨1⟩ : Ex8) ∈ HyperAdd.hadd (⟨4⟩ : Ex8) ⟨7⟩ := by
              change (1 : Fin 8) ∈ ex8AddFin 4 7; decide
            exact J.hadd_subset (hRJ.le (Or.inr (Or.inr (Or.inl rfl)))) hxJ hadd
        exact Hyperideal.eq_top_iff_one_mem.mpr h1_in
      exact hrad_max.isPrime

theorem ex8_gammaStar_zero_iff (x : Ex8) :
    gammaStar Ex8 x 0 ↔ x.val = 0 ∨ x.val = 4 := by
  have hnorm : gammaStar Ex8 =
      StronglyRegularRel.ofNormalHyperideal (gammaStarZero Ex8)
        (gammaStar Ex8).zeroHyperideal_isNormal :=
    (StronglyRegularRel.ofNormalHyperideal_zeroHyperideal (gammaStar Ex8)).symm
  rw [hnorm, StronglyRegularRel.ofNormalHyperideal_apply (gammaStarZero Ex8)
      (gammaStar Ex8).zeroHyperideal_isNormal x 0,
    AddSubhypergroup.quotientRel_iff_mem_haddRight, mem_haddRight_iff, gammaStarZero_ex8]
  change (∃ a : Ex8, (a.val = 0 ∨ a.val = 4) ∧ x.val ∈ ex8AddFin a.val 0) ↔
    x.val = 0 ∨ x.val = 4
  revert x; decide

theorem ex8_primitive_witness (x y : Ex8)
    (hxy : (x * y).val = 0 ∨ (x * y).val = 4) (hnx : ¬ (x.val = 0 ∨ x.val = 4)) :
    ∃ n ∈ ({0, 1, 2} : Finset ℕ), (y ^ n).val = 0 ∨ (y ^ n).val = 4 := by
  change (ex8MulFin x.val y.val = 0 ∨ ex8MulFin x.val y.val = 4) at hxy
  revert x y; decide

/-- Complete summary of the 8-element Krasner hyperring example (Section 4, lines 927–966):
1. `γ*(0) = {0, c}` and `γ*` is primitive (`IsPrimitiveRel (gammaStar Ex8)`) but not prime
   (`¬ IsPrimeRel (gammaStar Ex8)`),
2. `Ex8 / γ* ≃+* ZMod 4` and `Ex8 / √(γ*(0)) ≃+* ZMod 2`,
3. `I = {0, d}` is neither prime nor normal,
4. `M = {0, b, d, f}` is maximal and not normal, and `Spec(Ex8) = {M, √(γ*(0))}`. -/
theorem ex8_summary :
    gammaStarZero Ex8 = ex8GammaZero ∧
      IsPrimitiveRel (gammaStar Ex8) ∧
      ¬ IsPrimeRel (gammaStar Ex8) ∧
      Nonempty (FundamentalRing Ex8 ≃+* ZMod 4) ∧
      Nonempty (StronglyRegularRel.Quotient
        (StronglyRegularRel.ofNormalHyperideal ex8RadGammaZero ex8RadGammaZero_isNormal) ≃+*
        ZMod 2) ∧
      (¬ ex8IdealZeroD.IsPrime ∧ ¬ ex8IdealZeroD.IsNormal) ∧
      (ex8MaxNonNormal.IsMaximal ∧ ¬ ex8MaxNonNormal.IsNormal) ∧
      ∀ P : Spec Ex8, P.asHyperideal = ex8MaxNonNormal ∨ P.asHyperideal = ex8RadGammaZero := by
  refine ⟨gammaStarZero_ex8, ?_, ?_, ex8_fundamentalRing_equiv_zmod4,
    ex8_quotient_radical_equiv_zmod2, ⟨?_, ?_⟩, ex8MaxNonNormal_isMaximal_and_not_normal,
    fun P ↦ (ex8_spec_classification P.asHyperideal).mp P.isPrime⟩
  · intro x y hxy hnx
    rw [ex8_gammaStar_zero_iff] at hxy hnx
    rcases ex8_primitive_witness x y hxy hnx with ⟨n, _, hn⟩
    exact ⟨n, (ex8_gammaStar_zero_iff (y ^ n)).mpr hn⟩
  · intro hp
    have h25 : gammaStar Ex8 (⟨2⟩ * ⟨5⟩) 0 :=
      (ex8_gammaStar_zero_iff (⟨2⟩ * ⟨5⟩)).mpr (Or.inl rfl)
    rcases hp ⟨2⟩ ⟨5⟩ h25 with h2 | h5
    · rw [ex8_gammaStar_zero_iff] at h2; exact absurd h2 (by decide)
    · rw [ex8_gammaStar_zero_iff] at h5; exact absurd h5 (by decide)
  · intro hP
    rw [Hyperideal.isPrime_iff_mem_mul] at hP
    have had : (⟨2⟩ : Ex8) * ⟨7⟩ ∈ ex8IdealZeroD := by
      change (5 : Fin 8) = 0 ∨ (5 : Fin 8) = 5; exact Or.inr rfl
    rcases hP.2 ⟨2⟩ ⟨7⟩ had with h2 | h7
    · change (2 : Fin 8) = 0 ∨ (2 : Fin 8) = 5 at h2; omega
    · change (7 : Fin 8) = 0 ∨ (7 : Fin 8) = 5 at h7; omega
  · intro hnormD
    have hc := Hyperideal.isNormal_iff_gammaStarZero_le.mp hnormD
    rw [gammaStarZero_ex8] at hc
    have hcD : (⟨4⟩ : Ex8) ∈ ex8IdealZeroD := hc (Or.inr rfl)
    change (4 : Fin 8) = 0 ∨ (4 : Fin 8) = 5 at hcD
    omega

end EightElementExample

end Papers.arxiv_2502_15748
