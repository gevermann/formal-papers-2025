module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Aberlé, Chris Martens, Frank
   Pfenning, "Substructural Parametricity", arXiv:2503.03153, https://arxiv.org/abs/2503.03153.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03153.LogicalPredicate
import Papers.arxiv_2503_03153.FundamentalTheorem
import Papers.arxiv_2503_03153.BinaryFundamentalTheorem
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Group.Finset

/-!
# Uniform Classification Theorems for Polymorphic Pair Functions

Proves exact uniform extensionality theorems for polymorphic pair functions in the unrestricted
(Section 5) and linear (Section 9) fragments of C. B. Aberlé, Chris Martens, and Frank Pfenning,
*Substructural Parametricity* (`arXiv:2503.03153`).

## Main results

- `Papers.arxiv_2503_03153.unrestricted_pair_classification_hasType`,
  `unrestricted_pair_classification`: exact 4-way uniform extensionality for
  `· ⊢ e : ∀ α. α → (α → (α • α))` (Section 5, main.tex:754–761).
- `Papers.arxiv_2503_03153.linear_pair_classification`: exact 2-way uniform extensionality for
  `· ⊢_L e : ∀ α. α ⊸ (α ⊸ (α ⊗ α))` (Section 9, main.tex:1209–1213).
-/

namespace Papers.arxiv_2503_03153

public section

private def probeV0 : ClosedVal := ClosedVal.unit

private def probeW0 : ClosedVal := ClosedVal.pair ClosedVal.unit ClosedVal.unit

private theorem probeV0_ne_probeW0 : probeV0 ≠ probeW0 := by
  intro h
  have hv := congrArg ClosedVal.val h
  cases hv

/-- Generalized **Unrestricted Pair Classification Theorem (Section 5 of `arXiv:2503.03153`,
main.tex:754–761)**: if `· ⊢ e : ∀ α. α → (α → (α • α))` in the extended ordered calculus, then `e`
is uniformly extensionally equivalent to one of the four pair functions
`λ x. λ y. (x, y)`, `λ x. λ y. (y, x)`, `λ x. λ y. (x, x)`, or `λ x. λ y. (y, y)`. -/
public theorem unrestricted_pair_classification_hasType {sig : Sig} {e : Expr}
    (hder : HasType .ordered sig 0 [] [] e unrPairTy) :
    (∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair v w).val) ∨
    (∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair w v).val) ∨
    (∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair v v).val) ∨
    (∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair w w).val) := by
  have h1 := fundamental_ordered_closed (M := Unit) hder
  rcases h1 with ⟨fe, hev_e, hfe⟩
  rw [unrPairTy_eq, logVal_all_iff] at hfe
  let R₁ : SemRel Unit := fun _ x ↦ x = probeV0 ∨ x = probeW0
  have hfe1 := hfe R₁
  rw [logVal_uarrow_iff] at hfe1
  rcases hfe1 probeV0 (by rw [logVal_tvar_iff]; exact Or.inl rfl) with ⟨f₁, hev_f₁, hf₁⟩
  rw [logVal_uarrow_iff] at hf₁
  rcases hf₁ probeW0 (by rw [logVal_tvar_iff]; exact Or.inr rfl) with ⟨p₀, hev_p₀, hp₀⟩
  rw [logVal_fuse_iff] at hp₀
  rcases hp₀ with ⟨_, _, _, a₀, b₀, rfl, ha₀, hb₀⟩
  rw [logVal_tvar_iff] at ha₀ hb₀
  have hev₀ : Eval (.app (.app e probeV0.toExpr) probeW0.toExpr) (ClosedVal.pair a₀ b₀).val :=
    Eval.app_of_left (Eval.app_of_left hev_e hev_f₁) hev_p₀
  have htransfer : ∀ v w : ClosedVal,
      ∃ a b : ClosedVal,
        Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair a b).val ∧
        ((a₀ = probeV0 ∧ a = v) ∨ (a₀ = probeW0 ∧ a = w)) ∧
        ((b₀ = probeV0 ∧ b = v) ∨ (b₀ = probeW0 ∧ b = w)) := by
    intro v w
    have h2 := bin_fundamental_ordered_closed (M := Unit) hder
    rcases h2 with ⟨fe₁, fe₂, hev_e₁, hev_e₂, hfe₂⟩
    rw [unrPairTy_eq, binLogVal_all_iff] at hfe₂
    let R₂ : BinRel Unit := fun _ x y ↦ (x = probeV0 ∧ y = v) ∨ (x = probeW0 ∧ y = w)
    have hfe₂' := hfe₂ R₂
    rw [binLogVal_uarrow_iff] at hfe₂'
    rcases hfe₂' probeV0 v (by rw [binLogVal_tvar_iff]; exact Or.inl ⟨rfl, rfl⟩) with
      ⟨g₁, g₂, hev_g₁, hev_g₂, hg⟩
    rw [binLogVal_uarrow_iff] at hg
    rcases hg probeW0 w (by rw [binLogVal_tvar_iff]; exact Or.inr ⟨rfl, rfl⟩) with
      ⟨q₁, q₂, hev_q₁, hev_q₂, hq⟩
    rw [binLogVal_fuse_iff] at hq
    rcases hq with ⟨_, _, _, x₁, y₁, x₂, y₂, rfl, rfl, hx, hy⟩
    rw [binLogVal_tvar_iff] at hx hy
    have hevL : Eval (.app (.app e probeV0.toExpr) probeW0.toExpr) (ClosedVal.pair x₁ y₁).val :=
      Eval.app_of_left (Eval.app_of_left hev_e₁ hev_g₁) hev_q₁
    have hevR : Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair x₂ y₂).val :=
      Eval.app_of_left (Eval.app_of_left hev_e₂ hev_g₂) hev_q₂
    have hdet := hev₀.deterministic hevL
    simp only [ClosedVal.val_pair] at hdet
    injection hdet with hax hby
    have hax' : a₀ = x₁ := ClosedVal.ext hax
    have hby' : b₀ = y₁ := ClosedVal.ext hby
    exact ⟨x₂, y₂, hevR, hax'.symm ▸ hx, hby'.symm ▸ hy⟩
  rcases ha₀ with rfl | rfl <;> rcases hb₀ with rfl | rfl
  · right; right; left
    intro v w
    rcases htransfer v w with ⟨a, b, hev, ha, hb⟩
    have hav : a = v := by
      rcases ha with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h probeV0_ne_probeW0
    have hbv : b = v := by
      rcases hb with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h probeV0_ne_probeW0
    simpa [hav, hbv] using hev
  · left
    intro v w
    rcases htransfer v w with ⟨a, b, hev, ha, hb⟩
    have hav : a = v := by
      rcases ha with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h probeV0_ne_probeW0
    have hbw : b = w := by
      rcases hb with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h.symm probeV0_ne_probeW0
      · rfl
    simpa [hav, hbw] using hev
  · right; left
    intro v w
    rcases htransfer v w with ⟨a, b, hev, ha, hb⟩
    have haw : a = w := by
      rcases ha with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h.symm probeV0_ne_probeW0
      · rfl
    have hbv : b = v := by
      rcases hb with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h probeV0_ne_probeW0
    simpa [haw, hbv] using hev
  · right; right; right
    intro v w
    rcases htransfer v w with ⟨a, b, hev, ha, hb⟩
    have haw : a = w := by
      rcases ha with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h.symm probeV0_ne_probeW0
      · rfl
    have hbw : b = w := by
      rcases hb with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h.symm probeV0_ne_probeW0
      · rfl
    simpa [haw, hbw] using hev

/-- **Unrestricted Pair Classification Theorem (Section 5 of `arXiv:2503.03153`, main.tex:754–761)**
for the mixed ordered/unrestricted typing judgment `MixedHasType`. -/
public theorem unrestricted_pair_classification {e : Expr}
    (hder : MixedHasType 0 [] [] e unrPairTy) :
    (∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair v w).val) ∨
    (∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair w v).val) ∨
    (∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair v v).val) ∨
    (∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair w w).val) :=
  unrestricted_pair_classification_hasType (hder.toHasType (sig := emptySig))

/-- **Linear Pair Classification Theorem (Section 9 of `arXiv:2503.03153`, main.tex:1209–1213)**:
if `· ⊢_L e : ∀ α. α ⊸ (α ⊸ (α ⊗ α))` in the linear calculus, then `e` is uniformly extensionally
equivalent to either `λ x. λ y. (x, y)` or `λ x. λ y. (y, x)`. -/
public theorem linear_pair_classification {sig : Sig} {e : Expr}
    (hder : HasType .linear sig 0 [] [] e ordPairTy) :
    (∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair v w).val) ∨
    (∀ v w : ClosedVal, Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair w v).val) := by
  let a : Multiplicative (Multiset (Fin 2)) :=
    Multiplicative.ofAdd ({(0 : Fin 2)} : Multiset (Fin 2))
  let b : Multiplicative (Multiset (Fin 2)) :=
    Multiplicative.ofAdd ({(1 : Fin 2)} : Multiset (Fin 2))
  have ha_ne_b : a ≠ b := by
    intro h
    have h1 : ({(0 : Fin 2)} : Multiset (Fin 2)) = {(1 : Fin 2)} :=
      Multiplicative.ofAdd.injective h
    have hmem : (0 : Fin 2) ∈ ({(1 : Fin 2)} : Multiset (Fin 2)) :=
      h1 ▸ Multiset.mem_singleton_self 0
    exact Fin.zero_ne_one (Multiset.mem_singleton.mp hmem)
  have haa_ne_ab : a * a ≠ a * b := fun h ↦ ha_ne_b (mul_left_cancel h)
  have hbb_ne_ab : b * b ≠ a * b := fun h ↦ ha_ne_b.symm (mul_right_cancel h)
  have h1 := fundamental_linear_closed (M := Multiplicative (Multiset (Fin 2))) hder
  rcases h1 with ⟨fe, hev_e, hfe⟩
  rw [ordPairTy_eq, logVal_all_iff] at hfe
  let R₁ : SemRel (Multiplicative (Multiset (Fin 2))) :=
    fun m x ↦ (m = a ∧ x = probeV0) ∨ (m = b ∧ x = probeW0)
  have hfe1 := hfe R₁
  rw [logVal_rarrow_iff] at hfe1
  rcases hfe1 a probeV0 (by rw [logVal_tvar_iff]; exact Or.inl ⟨rfl, rfl⟩) with ⟨f₁, hev_f₁, hf₁⟩
  rw [one_mul, logVal_rarrow_iff] at hf₁
  rcases hf₁ b probeW0 (by rw [logVal_tvar_iff]; exact Or.inr ⟨rfl, rfl⟩) with ⟨p₀, hev_p₀, hp₀⟩
  rw [logVal_fuse_iff] at hp₀
  rcases hp₀ with ⟨m₁, m₂, hm, a₀, b₀, rfl, ha₀, hb₀⟩
  rw [logVal_tvar_iff] at ha₀ hb₀
  have hev₀ : Eval (.app (.app e probeV0.toExpr) probeW0.toExpr) (ClosedVal.pair a₀ b₀).val :=
    Eval.app_of_left (Eval.app_of_left hev_e hev_f₁) hev_p₀
  have htransfer : ∀ v w : ClosedVal,
      ∃ x y : ClosedVal,
        Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair x y).val ∧
        ((a₀ = probeV0 ∧ x = v) ∨ (a₀ = probeW0 ∧ x = w)) ∧
        ((b₀ = probeV0 ∧ y = v) ∨ (b₀ = probeW0 ∧ y = w)) := by
    intro v w
    have h2 := bin_fundamental_linear_closed (M := Multiplicative (Multiset (Fin 2))) hder
    rcases h2 with ⟨fe₁, fe₂, hev_e₁, hev_e₂, hfe₂⟩
    rw [ordPairTy_eq, binLogVal_all_iff] at hfe₂
    let R₂ : BinRel (Multiplicative (Multiset (Fin 2))) :=
      fun m x y ↦ (m = a ∧ x = probeV0 ∧ y = v) ∨ (m = b ∧ x = probeW0 ∧ y = w)
    have hfe₂' := hfe₂ R₂
    rw [binLogVal_rarrow_iff] at hfe₂'
    rcases hfe₂' a probeV0 v (by rw [binLogVal_tvar_iff]; exact Or.inl ⟨rfl, rfl, rfl⟩) with
      ⟨g₁, g₂, hev_g₁, hev_g₂, hg⟩
    rw [one_mul, binLogVal_rarrow_iff] at hg
    rcases hg b probeW0 w (by rw [binLogVal_tvar_iff]; exact Or.inr ⟨rfl, rfl, rfl⟩) with
      ⟨q₁, q₂, hev_q₁, hev_q₂, hq⟩
    rw [binLogVal_fuse_iff] at hq
    rcases hq with ⟨_, _, _, x₁, y₁, x₂, y₂, rfl, rfl, hx, hy⟩
    rw [binLogVal_tvar_iff] at hx hy
    have hevL : Eval (.app (.app e probeV0.toExpr) probeW0.toExpr) (ClosedVal.pair x₁ y₁).val :=
      Eval.app_of_left (Eval.app_of_left hev_e₁ hev_g₁) hev_q₁
    have hevR : Eval (.app (.app e v.toExpr) w.toExpr) (ClosedVal.pair x₂ y₂).val :=
      Eval.app_of_left (Eval.app_of_left hev_e₂ hev_g₂) hev_q₂
    have hdet := hev₀.deterministic hevL
    simp only [ClosedVal.val_pair] at hdet
    injection hdet with hax hby
    have hax' : a₀ = x₁ := ClosedVal.ext hax
    have hby' : b₀ = y₁ := ClosedVal.ext hby
    refine ⟨x₂, y₂, hevR, ?_, ?_⟩
    · rcases hx with ⟨_, hx1, hx2⟩ | ⟨_, hx1, hx2⟩
      · exact Or.inl ⟨hax'.trans hx1, hx2⟩
      · exact Or.inr ⟨hax'.trans hx1, hx2⟩
    · rcases hy with ⟨_, hy1, hy2⟩ | ⟨_, hy1, hy2⟩
      · exact Or.inl ⟨hby'.trans hy1, hy2⟩
      · exact Or.inr ⟨hby'.trans hy1, hy2⟩
  rcases ha₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hm.symm haa_ne_ab
  · left
    intro v w
    rcases htransfer v w with ⟨x, y, hev, hx, hy⟩
    have hxv : x = v := by
      rcases hx with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h probeV0_ne_probeW0
    have hyw : y = w := by
      rcases hy with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h.symm probeV0_ne_probeW0
      · rfl
    simpa [hxv, hyw] using hev
  · right
    intro v w
    rcases htransfer v w with ⟨x, y, hev, hx, hy⟩
    have hxw : x = w := by
      rcases hx with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h.symm probeV0_ne_probeW0
      · rfl
    have hyv : y = v := by
      rcases hy with ⟨_, rfl⟩ | ⟨h, _⟩
      · rfl
      · exact absurd h probeV0_ne_probeW0
    simpa [hxw, hyv] using hev
  · exact absurd hm.symm hbb_ne_ab

end

end Papers.arxiv_2503_03153
