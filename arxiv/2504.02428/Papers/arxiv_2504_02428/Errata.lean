module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Semigroup
   Congruences and Subsemigroups of the Direct Square", arXiv:2504.02428v1,
   https://arxiv.org/abs/2504.02428v1, DOI: https://doi.org/10.1017/S0004972725100166. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Pairing
public import Papers.arxiv_2504_02428.NonGroupDSC

/-!
# Counterexamples for Section 4 Errata (`README.md#formalization-notes`)

This module provides compiling, standard-Lean-axioms-only counterexamples establishing the two
missing hypotheses documented in `README.md#formalization-notes` for Section 4 of Callum
Barber and Nik Ruškuc, *Semigroup Congruences and Subsemigroups of the Direct Square*
(`arXiv:2504.02428`):

1. **Missing matrix-action compatibility $p_{a \triangleright s, b} = p_{a, s \triangleleft b}$
   (Definition 4.1 / line 518 / Theorem 4.3)**: `erratum_incompatible_byleen_subsingleton`
   constructs faithful actions of `ℤˣ` on $\mathbb{N}$ and a 2-transitive matrix
   `erratumIncompatibleP` over $W = \mathbb{N} \cup \mathbb{N} \cup \mathbb{Z}^\times$ for which
   the overlap $(0 \triangleright (-1)) \cdot 0 = 0 \cdot ((-1) \triangleleft 0)$ forces
   `byleenOfA 0 = byleenOfA 1` and collapses $\mathcal{C}^1(\mathbb{Z}^\times; \alpha, \beta; P)$
   to a trivial one-element monoid (`Subsingleton`), refuting both unique normal form and the claim
   that $\mathcal{C}^1$ has two diagonal subsemigroups.
2. **Missing cardinality hypothesis $|A| \ge 2$ (or $|B| \ge 2$) (Definition 4.2 / line 532 /
   Theorem 4.3)**: `erratum_singleton_byleen_not_isDSC` shows that for $|A| = |B| = |S| = 1$ with
   $P((), ()) = 1$, all literal hypotheses of Definitions 4.1–4.2 (and compatibility) hold while
   $\mathcal{C}^1(S; \alpha, \beta; P) \cong B$ (the bicyclic monoid), which is not DSC.
-/

public section

namespace Papers.arxiv_2504_02428

open Semigroup

/-! ### 1. Erratum 1: Incompatible 2-Transitive Matrix Collapse -/

section IncompatibleMatrixCounterexample

/-- Involution swapping $0 \leftrightarrow 1$ on $\mathbb{N}$ and fixing $n \ge 2$. -/
private def swap01 : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

private lemma swap01_swap01 (n : ℕ) : swap01 (swap01 n) = n := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k => rfl

/-- Faithful right action of `ℤˣ` on $\mathbb{N}$ swapping $0 \leftrightarrow 1$ under $-1$. -/
def erratumRightAction : ℕ → ℤˣ → ℕ :=
  fun n g ↦ if g = 1 then n else swap01 n

/-- Faithful left action of `ℤˣ` on $\mathbb{N}$ swapping $0 \leftrightarrow 1$ under $-1$. -/
def erratumLeftAction : ℤˣ → ℕ → ℕ :=
  fun g n ↦ if g = 1 then n else swap01 n

private lemma unitsInt_eq_one_or_neg_one (g : ℤˣ) : g = 1 ∨ g = -1 := Int.units_eq_one_or g

theorem isFaithfulRightAction_erratumRightAction :
    IsFaithfulRightAction erratumRightAction := by
  refine isFaithfulRightAction_iff.mpr
    ⟨isRightMonoidAction_iff.mpr ⟨fun a s t ↦ ?_, fun a ↦ by simp [erratumRightAction]⟩,
     fun s t hst ↦ ?_⟩
  · rcases unitsInt_eq_one_or_neg_one s with rfl | rfl <;>
      rcases unitsInt_eq_one_or_neg_one t with rfl | rfl <;>
      simp [erratumRightAction, swap01_swap01]
  · rcases unitsInt_eq_one_or_neg_one s with rfl | rfl <;>
      rcases unitsInt_eq_one_or_neg_one t with rfl | rfl
    · exact (hst rfl).elim
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact (hst rfl).elim

theorem isFaithfulLeftAction_erratumLeftAction :
    IsFaithfulLeftAction erratumLeftAction := by
  refine isFaithfulLeftAction_iff.mpr
    ⟨isLeftMonoidAction_iff.mpr ⟨fun s t b ↦ ?_, fun b ↦ by simp [erratumLeftAction]⟩,
     fun s t hst ↦ ?_⟩
  · rcases unitsInt_eq_one_or_neg_one s with rfl | rfl <;>
      rcases unitsInt_eq_one_or_neg_one t with rfl | rfl <;>
      simp [erratumLeftAction, swap01_swap01]
  · rcases unitsInt_eq_one_or_neg_one s with rfl | rfl <;>
      rcases unitsInt_eq_one_or_neg_one t with rfl | rfl
    · exact (hst rfl).elim
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact (hst rfl).elim

/-- Explicit 2-transitive $\mathbb{N} \times \mathbb{N}$ matrix over
`ByleenAlphabet ℕ ℕ ℤˣ` whose entries at $(1, 0)$ and $(0, 1)$ disagree (`inlA 0 ≠ inlA 1`),
violating $p_{a \triangleright s, b} = p_{a, s \triangleleft b}$ at $(a, s, b) = (0, -1, 0)$. -/
noncomputable def erratumIncompatibleP : ℕ → ℕ → ByleenAlphabet ℕ ℕ ℤˣ :=
  let decW : ℕ → ByleenAlphabet ℕ ℕ ℤˣ :=
    (@exists_surjective_nat (ByleenAlphabet ℕ ℕ ℤˣ) ⟨inrS 1⟩ _).choose
  fun a b ↦
    if a = 1 ∧ b = 0 then inlA 0
    else if a = 0 ∧ b = 1 then inlA 1
    else if a < b then
      let code := (Nat.unpair b).1
      let a₁ := (Nat.unpair (Nat.unpair code).1).1
      let k₁ := (Nat.unpair (Nat.unpair code).2).1
      let k₂ := (Nat.unpair (Nat.unpair code).2).2
      if a = a₁ then decW k₁ else decW k₂
    else if b < a then
      let code := (Nat.unpair a).1
      let b₁ := (Nat.unpair (Nat.unpair code).1).1
      let k₁ := (Nat.unpair (Nat.unpair code).2).1
      let k₂ := (Nat.unpair (Nat.unpair code).2).2
      if b = b₁ then decW k₁ else decW k₂
    else
      inrS 1

theorem isTwoTransitiveMatrix_erratumIncompatibleP :
    IsTwoTransitiveMatrix erratumIncompatibleP := by
  have hdecW : Function.Surjective
      (@exists_surjective_nat (ByleenAlphabet ℕ ℕ ℤˣ) ⟨inrS 1⟩ _).choose :=
    (@exists_surjective_nat (ByleenAlphabet ℕ ℕ ℤˣ) ⟨inrS 1⟩ _).choose_spec
  refine isTwoTransitiveMatrix_iff.mpr ⟨?_, ?_⟩
  · intro a₁ a₂ ha c₁ c₂
    obtain ⟨k₁, hk₁⟩ := hdecW c₁
    obtain ⟨k₂, hk₂⟩ := hdecW c₂
    let code := Nat.pair (Nat.pair a₁ a₂) (Nat.pair k₁ k₂)
    let b := Nat.pair code (max a₁ a₂ + 2)
    have hb_ge : max a₁ a₂ + 2 ≤ b := Nat.right_le_pair code (max a₁ a₂ + 2)
    have ha₁_lt : a₁ < b := by omega
    have ha₂_lt : a₂ < b := by omega
    have hb_ne0 : b ≠ 0 := by omega
    have hb_ne1 : b ≠ 1 := by omega
    refine ⟨b, ?_, ?_⟩
    · simp only [erratumIncompatibleP, hb_ne0, hb_ne1, and_false, ↓reduceIte, ha₁_lt,
        b, code, Nat.unpair_pair, hk₁]
    · simp only [erratumIncompatibleP, hb_ne0, hb_ne1, and_false, ↓reduceIte, ha₂_lt,
        b, code, Nat.unpair_pair, ha.symm, hk₂]
  · intro b₁ b₂ hb c₁ c₂
    obtain ⟨k₁, hk₁⟩ := hdecW c₁
    obtain ⟨k₂, hk₂⟩ := hdecW c₂
    let code := Nat.pair (Nat.pair b₁ b₂) (Nat.pair k₁ k₂)
    let a := Nat.pair code (max b₁ b₂ + 2)
    have ha_ge : max b₁ b₂ + 2 ≤ a := Nat.right_le_pair code (max b₁ b₂ + 2)
    have hb₁_lt : b₁ < a := by omega
    have hb₂_lt : b₂ < a := by omega
    have ha_ne0 : a ≠ 0 := by omega
    have ha_ne1 : a ≠ 1 := by omega
    have hnot_lt₁ : ¬ a < b₁ := by omega
    have hnot_lt₂ : ¬ a < b₂ := by omega
    refine ⟨a, ?_, ?_⟩
    · simp only [erratumIncompatibleP, ha_ne0, ha_ne1, false_and, ↓reduceIte, hnot_lt₁, hb₁_lt,
        a, code, Nat.unpair_pair, hk₁]
    · simp only [erratumIncompatibleP, ha_ne0, ha_ne1, false_and, ↓reduceIte, hnot_lt₂, hb₂_lt,
        a, code, Nat.unpair_pair, hb.symm, hk₂]

/-- **Erratum 1 counterexample (Definition 4.1 / line 518 / Theorem 4.3)**:
With faithful actions of `ℤˣ` on $\mathbb{N}$ and the 2-transitive matrix `erratumIncompatibleP`,
the unresolved overlap $(0 \triangleright (-1)) \cdot 0 = 0 \cdot ((-1) \triangleleft 0)$ forces
`byleenOfA 0 = byleenOfA 1`, which collapses $\mathcal{C}^1(\mathbb{Z}^\times; \alpha, \beta; P)$
to a trivial one-element monoid (`Subsingleton`). Hence unique normal form fails and
$\mathcal{C}^1(\mathbb{Z}^\times; \alpha, \beta; P)$ has only one diagonal subsemigroup
($\Delta = \top$), not two. -/
theorem erratum_incompatible_byleen_subsingleton :
    let T := ByleenMonoid erratumRightAction erratumLeftAction erratumIncompatibleP
    IsFaithfulRightAction erratumRightAction ∧
      IsFaithfulLeftAction erratumLeftAction ∧
      IsTwoTransitiveMatrix erratumIncompatibleP ∧
      Subsingleton T ∧
      diagonalSubsemigroup T = ⊤ := by
  let T := ByleenMonoid erratumRightAction erratumLeftAction erratumIncompatibleP
  have hP := isTwoTransitiveMatrix_erratumIncompatibleP
  have h01 : (byleenOfA (0 : ℕ) : T) = byleenOfA 1 := by
    have h_lhs : (byleenOfA (0 : ℕ) : T) * byleenOfS (-1 : ℤˣ) * byleenOfB (0 : ℕ) =
        byleenOfA 0 := by
      rw [byleenOfA_mul_byleenOfS, byleenOfA_mul_byleenOfB]
      have hval : erratumIncompatibleP (erratumRightAction 0 (-1 : ℤˣ)) 0 = inlA 0 := by
        have ha : erratumRightAction 0 (-1 : ℤˣ) = 1 := by decide
        rw [ha]
        simp [erratumIncompatibleP]
      rw [hval, byleenOfW_inlA]
    have h_rhs : (byleenOfA (0 : ℕ) : T) * (byleenOfS (-1 : ℤˣ) * byleenOfB (0 : ℕ)) =
        byleenOfA 1 := by
      rw [byleenOfS_mul_byleenOfB, byleenOfA_mul_byleenOfB]
      have hval : erratumIncompatibleP 0 (erratumLeftAction (-1 : ℤˣ) 0) = inlA 1 := by
        have hb : erratumLeftAction (-1 : ℤˣ) 0 = 1 := by decide
        rw [hb]
        simp [erratumIncompatibleP]
      rw [hval, byleenOfW_inlA]
    rw [← h_lhs, mul_assoc, h_rhs]
  have hW_eq : ∀ w : ByleenAlphabet ℕ ℕ ℤˣ, (byleenOfW w : T) = 1 := by
    intro w
    have hne : (FreeMonoid.of (0 : ℕ)) ≠ FreeMonoid.of 1 :=
      fun h ↦ by cases FreeMonoid.of_injective h
    obtain ⟨d₁, d₂, hd⟩ := byleen_claim3 (α := erratumRightAction) (β := erratumLeftAction)
      hP hne w (inrS 1)
    have h1 := congrArg Prod.fst hd
    have h2 := congrArg Prod.snd hd
    simp only [Prod.fst_mul, Prod.snd_mul, byleenWordA_of, byleenOfW_inrS, byleenOfS_one] at h1 h2
    calc (byleenOfW w : T) = d₂ * byleenOfA 0 * d₁ := h1
      _ = d₂ * byleenOfA 1 * d₁ := by rw [h01]
      _ = 1 := h2.symm
  have hsub : Subsingleton T := by
    refine ⟨fun t₁ t₂ ↦ ?_⟩
    have ht_one : ∀ t : T, t = 1 := by
      intro t
      obtain ⟨w, rfl⟩ := byleenMk_surjective (α := erratumRightAction)
        (β := erratumLeftAction) (P := erratumIncompatibleP) t
      induction w using FreeMonoid.inductionOn' with
      | one => exact map_one byleenMk
      | of_mul c w ih =>
        rw [map_mul, byleenMk_of, hW_eq c, ih, mul_one]
    rw [ht_one t₁, ht_one t₂]
  have hdiag_top : diagonalSubsemigroup T = ⊤ := by
    ext ⟨t₁, t₂⟩
    simp [Subsingleton.elim t₁ t₂]
  exact ⟨isFaithfulRightAction_erratumRightAction, isFaithfulLeftAction_erratumLeftAction,
    hP, hsub, hdiag_top⟩

end IncompatibleMatrixCounterexample

/-! ### 2. Erratum 2: Singleton-Alphabet Vacuous 2-Transitivity Counterexample -/

section SingletonAlphabetCounterexample

/-- Singleton-alphabet right action for $A = S = \mathrm{Unit}$. -/
def erratumSingletonAlpha : Unit → Unit → Unit := fun _ _ ↦ ()

/-- Singleton-alphabet left action for $S = B = \mathrm{Unit}$. -/
def erratumSingletonBeta : Unit → Unit → Unit := fun _ _ ↦ ()

/-- Singleton-alphabet $1 \times 1$ matrix with entry $1 \in S \subseteq W$. -/
def erratumSingletonP : Unit → Unit → ByleenAlphabet Unit Unit Unit := fun _ _ ↦ inrS ()

/-- **Erratum 2 counterexample (Definition 4.2 / line 532 / Theorem 4.3)**:
When $|A| = |B| = |S| = 1$ with $P((), ()) = 1$, all literal hypotheses of Definitions 4.1–4.2
(and matrix compatibility) hold, yet $\mathcal{C}^1(S; \alpha, \beta; P) \cong B$ (the bicyclic
monoid), which is not DSC. -/
theorem erratum_singleton_byleen_not_isDSC :
    let T := ByleenMonoid erratumSingletonAlpha erratumSingletonBeta erratumSingletonP
    IsFaithfulRightAction erratumSingletonAlpha ∧
      IsFaithfulLeftAction erratumSingletonBeta ∧
      IsCompatibleByleenMatrix erratumSingletonAlpha erratumSingletonBeta erratumSingletonP ∧
      IsTwoTransitiveMatrix erratumSingletonP ∧
      Nonempty (T ≃* BicyclicMonoid) ∧
      ¬ IsDSC T := by
  let T := ByleenMonoid erratumSingletonAlpha erratumSingletonBeta erratumSingletonP
  have hα : IsFaithfulRightAction erratumSingletonAlpha :=
    isFaithfulRightAction_iff.mpr
      ⟨isRightMonoidAction_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩,
       fun _ _ h ↦ (h rfl).elim⟩
  have hβ : IsFaithfulLeftAction erratumSingletonBeta :=
    isFaithfulLeftAction_iff.mpr
      ⟨isLeftMonoidAction_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩,
       fun _ _ h ↦ (h rfl).elim⟩
  have hCompat : IsCompatibleByleenMatrix erratumSingletonAlpha erratumSingletonBeta
      erratumSingletonP := isCompatibleByleenMatrix_iff.mpr fun _ _ _ ↦ rfl
  have hP : IsTwoTransitiveMatrix erratumSingletonP :=
    isTwoTransitiveMatrix_iff.mpr ⟨fun _ _ h ↦ (h rfl).elim, fun _ _ h ↦ (h rfl).elim⟩
  let toB : FreeMonoid (ByleenAlphabet Unit Unit Unit) →* BicyclicMonoid :=
    FreeMonoid.lift fun w ↦
      match w with
      | Sum.inl () => BicyclicMonoid.p
      | Sum.inr (Sum.inl ()) => BicyclicMonoid.q
      | Sum.inr (Sum.inr ()) => 1
  have hker : ByleenCon erratumSingletonAlpha erratumSingletonBeta erratumSingletonP ≤
      Con.ker toB := by
    rw [byleenCon_def]
    refine Con.conGen_le.mpr fun u v hrel ↦ ?_
    change toB u = toB v
    rcases hrel with ⟨a, b⟩ | ⟨a, s⟩ | ⟨s, b⟩ | ⟨s, t⟩ | _
    · simp [toB, erratumSingletonP, BicyclicMonoid.p_mul_q]
    · simp [toB]
    · simp [toB]
    · simp [toB]
    · simp [toB]
  let φ : T →* BicyclicMonoid :=
    (ByleenCon erratumSingletonAlpha erratumSingletonBeta erratumSingletonP).lift toB hker
  have hφ_mk : ∀ w : FreeMonoid (ByleenAlphabet Unit Unit Unit),
      φ (byleenMk w) = toB w := fun w ↦ by
    rw [byleenMk_def]
    rfl
  have hφ_A : φ (byleenOfA ()) = BicyclicMonoid.p := by
    rw [byleenOfA_def, byleenOfW_def, hφ_mk]
    simp [toB]
  have hφ_B : φ (byleenOfB ()) = BicyclicMonoid.q := by
    rw [byleenOfB_def, byleenOfW_def, hφ_mk]
    simp [toB]
  have hφ_wordA : ∀ u : FreeMonoid Unit,
      φ (byleenWordA u) = BicyclicMonoid.p ^ u.toList.length := by
    intro u
    induction u using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul a u ih =>
      simp [map_mul, hφ_A, ih, pow_succ']
  have hφ_wordB : ∀ v : FreeMonoid Unit,
      φ (byleenWordB v) = BicyclicMonoid.q ^ v.toList.length := by
    intro v
    induction v using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul b v ih =>
      simp [map_mul, hφ_B, ih, pow_succ']
  have hbij : Function.Bijective φ := by
    constructor
    · intro t₁ t₂ hEq
      obtain ⟨v₁, s₁, u₁, rfl⟩ := exists_byleen_normalForm t₁
      obtain ⟨v₂, s₂, u₂, rfl⟩ := exists_byleen_normalForm t₂
      have hs₁ : s₁ = 1 := rfl
      have hs₂ : s₂ = 1 := rfl
      rw [hs₁, hs₂, byleenOfS_one, mul_one, mul_one] at hEq ⊢
      rw [map_mul, map_mul, hφ_wordB, hφ_wordB, hφ_wordA, hφ_wordA,
        BicyclicMonoid.q_pow_mul_p_pow_inj] at hEq
      have hv : v₁ = v₂ := FreeMonoid.ext (List.ext_getElem hEq.1 fun _ _ _ ↦ rfl)
      have hu : u₁ = u₂ := FreeMonoid.ext (List.ext_getElem hEq.2 fun _ _ _ ↦ rfl)
      rw [hv, hu]
    · rintro ⟨m, n⟩
      refine ⟨byleenWordB (FreeMonoid.ofList (List.replicate m ())) *
        byleenWordA (FreeMonoid.ofList (List.replicate n ())), ?_⟩
      rw [map_mul, hφ_wordB, hφ_wordA]
      simp only [List.length_replicate]
      exact BicyclicMonoid.q_pow_mul_p_pow m n
  let e : T ≃* BicyclicMonoid := MulEquiv.ofBijective φ hbij
  exact ⟨hα, hβ, hCompat, hP, ⟨e⟩, fun hDSC ↦
    not_isDSC_bicyclicMonoid ((isDSC_iff_of_mulEquiv e).mp hDSC)⟩

end SingletonAlphabetCounterexample

end Papers.arxiv_2504_02428
