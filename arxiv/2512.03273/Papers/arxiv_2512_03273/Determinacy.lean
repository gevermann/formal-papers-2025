module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.Defs

/-!
# Determinacy of Balancing Games (`arXiv:2512.03273`, Section 1)

This module formalizes the determinacy theorem for balancing games from
Section 1 of Imre Bárány and Jeck Lim, *"Balancing games on unbounded sets"* (`arXiv:2512.03273`),
together with the subset-sum winning criterion and non-vacuity witnesses on `Fin 2 → ℝ`:

- **Determinacy**: `pusherWins_iff_not_exists_isVClosed`,
  `chooserWins_iff_exists_isVClosed`, and `determined_iff`.
- **Zonotope / subset-sum winning criterion**: `chooserWins_of_vadd_subsetSums`.
- **Concrete non-vacuity witnesses on `Fin 2 → ℝ`**: non-parallelism of `{![1, 1], ![1, -1]}` and
  contrasting Chooser-win and Pusher-win thresholds (`K = {x | ∀ i, x i ≤ 1}` versus
  `K = {x | ∀ i, x i ≤ 0}`).

## Main declarations

- `Papers.arxiv_2512_03273.pusherWins_iff_not_exists_isVClosed`,
  `Papers.arxiv_2512_03273.chooserWins_iff_exists_isVClosed`,
  `Papers.arxiv_2512_03273.determined_iff`,
  `Papers.arxiv_2512_03273.chooserWins_of_vadd_subsetSums`.
- `Papers.arxiv_2512_03273.isNonParallel_fin_two_witness`,
  `Papers.arxiv_2512_03273.chooserWins_fin_two_witness`,
  `Papers.arxiv_2512_03273.pusherWins_fin_two_witness`.

## Source correspondence

Formalizes Section 1, `\label{th:determined}` of `main.tex`,
together with the `P(V)` translate sufficiency used in Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset
open scoped Pointwise

section Determinacy

variable {E : Type*} [AddCommGroup E]

/-- `PusherCanForceOut V K x` holds inductively when Pusher can force the game state out of `K`
starting from `x`: either `x ∉ K` (`base`), or there is `v ∈ V` such that Pusher can force out
from both `x + v` and `x - v` (`step`). -/
private inductive PusherCanForceOut (V K : Set E) : E → Prop
  | base {x : E} (hx : x ∉ K) : PusherCanForceOut V K x
  | step {x v : E} (hv : v ∈ V)
      (hplus : PusherCanForceOut V K (x + v))
      (hminus : PusherCanForceOut V K (x - v)) :
      PusherCanForceOut V K x

/-- The complement `{x | ¬ PusherCanForceOut V K x}` is `V`-closed. -/
private lemma isVClosed_not_pusherCanForceOut (V K : Set E) :
    IsVClosed V {x : E | ¬ PusherCanForceOut V K x} := by
  rw [isVClosed_iff]
  intro t ht v hv
  by_contra hnot
  push Not at hnot
  obtain ⟨hnotPlus, hnotMinus⟩ := hnot
  simp only [Set.mem_ofPred_eq, not_not] at hnotPlus hnotMinus
  exact ht (PusherCanForceOut.step hv hnotPlus hnotMinus)

/-- Every point from which Pusher cannot force out of `K` belongs to `K`. -/
private lemma not_pusherCanForceOut_subset (V K : Set E) :
    {x : E | ¬ PusherCanForceOut V K x} ⊆ K := by
  intro x hx
  by_contra hxK
  exact hx (PusherCanForceOut.base hxK)

private lemma gameStateFrom_succ_shift {V : Set E} (P : PusherStrategy V) (C : ChooserStrategy V)
    (x : E) (hist₀ : List (V × Bool)) (v : V) (hP : P hist₀ = some v) (k : ℕ) :
    gameStateFrom P C x hist₀ (k + 1) =
      gameStateFrom P C (x + (if C hist₀ v then (1 : ℤ) else -1) • v.1)
        (hist₀ ++ [(v, C hist₀ v)]) k := by
  induction k with
  | zero => simp [gameStateFrom_succ, hP]
  | succ k ih =>
    rw [gameStateFrom_succ, ih, gameStateFrom_succ]

private lemma gameStateFrom_cons_prefix {V : Set E} (P P' : PusherStrategy V)
    (C C' : ChooserStrategy V) (m₀ : V × Bool)
    (hP : ∀ h, P (m₀ :: h) = P' h) (hC : ∀ h w, C (m₀ :: h) w = C' h w)
    (x : E) (h₀ : List (V × Bool)) (k : ℕ) :
    gameStateFrom P C x (m₀ :: h₀) k =
      (gameStateFrom P' C' x h₀ k).map (fun (z, h) ↦ (z, m₀ :: h)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gameStateFrom_succ, gameStateFrom_succ, ih]
    cases gameStateFrom P' C' x h₀ k with
    | none => rfl
    | some zh =>
      rcases zh with ⟨z, h⟩
      simp only [Option.map_some, hP h]
      cases P' h with
      | none => rfl
      | some v => simp [hC h v, List.cons_append]

/-- Any point `x` satisfying `PusherCanForceOut V K x` admits a Pusher strategy forcing the
game state out of `K` when started from position `x`. -/
private lemma exists_pusherWinsFrom_of_pusherCanForceOut {V K : Set E} {x : E}
    (hx : PusherCanForceOut V K x) :
    ∃ P : PusherStrategy V,
      ∀ C : ChooserStrategy V, ∃ k z hist, gameStateFrom P C x [] k = some (z, hist) ∧ z ∉ K := by
  induction hx with
  | @base x hx =>
    exact ⟨fun _ ↦ none, fun _ ↦ ⟨0, x, [], gameStateFrom_zero _ _ _ _, hx⟩⟩
  | @step x v hv _ _ ihplus ihminus =>
    obtain ⟨P₁, hP₁⟩ := ihplus
    obtain ⟨P₂, hP₂⟩ := ihminus
    let P : PusherStrategy V := fun
      | [] => some ⟨v, hv⟩
      | (_, true) :: rest => P₁ rest
      | (_, false) :: rest => P₂ rest
    refine ⟨P, fun C ↦ ?_⟩
    let b₀ : Bool := C [] ⟨v, hv⟩
    let m₀ : V × Bool := (⟨v, hv⟩, b₀)
    have hshift : ∀ k, gameStateFrom P C x [] (k + 1) =
        gameStateFrom P C (x + (if b₀ then (1 : ℤ) else -1) • v) [m₀] k :=
      fun k ↦ gameStateFrom_succ_shift P C x [] ⟨v, hv⟩ rfl k
    let C' : ChooserStrategy V := fun h w ↦ C (m₀ :: h) w
    cases hb₀ : b₀ with
    | true =>
      obtain ⟨k, z, hist, hk, hz⟩ := hP₁ C'
      have hpref := gameStateFrom_cons_prefix P P₁ C C' m₀
        (fun h ↦ by simp [P, m₀, hb₀]) (fun h w ↦ rfl) (x + v) [] k
      refine ⟨k + 1, z, m₀ :: hist, ?_, hz⟩
      rw [hshift, hb₀]
      simpa [one_zsmul] using hpref.trans (by simp [hk])
    | false =>
      obtain ⟨k, z, hist, hk, hz⟩ := hP₂ C'
      have hpref := gameStateFrom_cons_prefix P P₂ C C' m₀
        (fun h ↦ by simp [P, m₀, hb₀]) (fun h w ↦ rfl) (x - v) [] k
      refine ⟨k + 1, z, m₀ :: hist, ?_, hz⟩
      rw [hshift, hb₀]
      simpa [neg_one_zsmul, sub_eq_add_neg] using hpref.trans (by simp [hk])

private def positionOfHist {V : Set E} (hist : List (V × Bool)) : E :=
  hist.foldl (fun z (vb : V × Bool) ↦ z + (if vb.2 then (1 : ℤ) else -1) • vb.1.1) 0

private lemma positionOfHist_append {V : Set E} (hist : List (V × Bool)) (vb : V × Bool) :
    positionOfHist (hist ++ [vb]) =
      positionOfHist hist + (if vb.2 then (1 : ℤ) else -1) • vb.1.1 := by
  simp [positionOfHist, List.foldl_append]

private noncomputable def chooserStrategyOfIsVClosed (V T : Set E) : ChooserStrategy V :=
  fun hist v ↦ by
    classical
    exact if positionOfHist hist + v.1 ∈ T then true else false

private lemma chooserWins_of_isVClosed {V K T : Set E} (hT : IsVClosed V T)
    (h0 : (0 : E) ∈ T) (hTK : T ⊆ K) :
    ChooserWins V K (chooserStrategyOfIsVClosed V T) := by
  rw [chooserWins_iff]
  intro P k z hist hstate
  suffices hinv : ∀ k z hist,
      gameState P (chooserStrategyOfIsVClosed V T) k = some (z, hist) →
        z = positionOfHist hist ∧ z ∈ T from
    hTK (hinv k z hist hstate).2
  intro n
  induction n with
  | zero =>
    intro z' hist' h
    simp only [gameState_zero, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, h0⟩
  | succ n ih =>
    intro z' hist' h
    rw [gameState_def, gameStateFrom_succ] at h
    cases hk : gameStateFrom P (chooserStrategyOfIsVClosed V T) 0 [] n with
    | none => simp [hk] at h
    | some zh =>
      rcases zh with ⟨z₀, hist₀⟩
      rw [hk] at h
      cases hP : P hist₀ with
      | none => simp [hP] at h
      | some v =>
        simp only [hP, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hz₀pos, hz₀T⟩ := ih z₀ hist₀ (by simpa [gameState_def] using hk)
        refine ⟨?_, ?_⟩
        · rw [positionOfHist_append, hz₀pos]
        · by_cases hplus : z₀ + v.1 ∈ T
          · have hpos : positionOfHist hist₀ + v.1 ∈ T := hz₀pos ▸ hplus
            have hb : chooserStrategyOfIsVClosed V T hist₀ v = true := by
              classical
              change (if positionOfHist hist₀ + v.1 ∈ T then true else false) = true
              split_ifs
              rfl
            simpa [hb, one_zsmul] using hplus
          · have hpos : positionOfHist hist₀ + v.1 ∉ T := hz₀pos ▸ hplus
            have hb : chooserStrategyOfIsVClosed V T hist₀ v = false := by
              classical
              change (if positionOfHist hist₀ + v.1 ∈ T then true else false) = false
              split_ifs
              rfl
            have hminus : z₀ - v.1 ∈ T :=
              (isVClosed_iff.mp hT z₀ hz₀T v.1 v.2).resolve_left hplus
            simpa [hb, neg_one_zsmul, sub_eq_add_neg] using hminus

private lemma not_chooserWins_of_pusherWins {V K : Set E} {P : PusherStrategy V}
    (hP : PusherWins V K P) {C : ChooserStrategy V} (hC : ChooserWins V K C) : False := by
  obtain ⟨k, z, hist, hk, hz⟩ := (pusherWins_iff.mp hP) C
  exact hz ((chooserWins_iff.mp hC) P k z hist hk)

/-- **Determinacy (Pusher side)**: Pusher has a winning strategy in `G(V, K)` if and only if
there is no `V`-closed set `T` with `0 ∈ T ⊆ K`. -/
theorem pusherWins_iff_not_exists_isVClosed (V K : Set E) :
    (∃ P : PusherStrategy V, PusherWins V K P) ↔
      ¬ ∃ T : Set E, IsVClosed V T ∧ (0 : E) ∈ T ∧ T ⊆ K := by
  constructor
  · rintro ⟨P, hP⟩ ⟨T, hT, h0, hTK⟩
    exact not_chooserWins_of_pusherWins hP (chooserWins_of_isVClosed hT h0 hTK)
  · intro hno
    have hforce : PusherCanForceOut V K 0 := by
      by_contra hnot
      exact hno ⟨{x : E | ¬ PusherCanForceOut V K x},
        isVClosed_not_pusherCanForceOut V K, hnot, not_pusherCanForceOut_subset V K⟩
    obtain ⟨P, hP⟩ := exists_pusherWinsFrom_of_pusherCanForceOut hforce
    exact ⟨P, pusherWins_iff.mpr fun C ↦ by simpa [gameState_def] using hP C⟩

/-- **Determinacy (Chooser side)**: Chooser has a winning strategy in `G(V, K)` if and only if
there exists a `V`-closed set `T` with `0 ∈ T ⊆ K`. -/
theorem chooserWins_iff_exists_isVClosed (V K : Set E) :
    (∃ C : ChooserStrategy V, ChooserWins V K C) ↔
      ∃ T : Set E, IsVClosed V T ∧ (0 : E) ∈ T ∧ T ⊆ K := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra hno
    obtain ⟨P, hP⟩ := (pusherWins_iff_not_exists_isVClosed V K).mpr hno
    exact not_chooserWins_of_pusherWins hP hC
  · rintro ⟨T, hT, h0, hTK⟩
    exact ⟨chooserStrategyOfIsVClosed V T, chooserWins_of_isVClosed hT h0 hTK⟩

/-- **Determinacy of the balancing game `G(V, K)`**: Pusher has a winning strategy if and only if
Chooser does not have a winning strategy. -/
theorem determined_iff (V K : Set E) :
    (∃ P : PusherStrategy V, PusherWins V K P) ↔
      ¬ ∃ C : ChooserStrategy V, ChooserWins V K C := by
  rw [pusherWins_iff_not_exists_isVClosed, chooserWins_iff_exists_isVClosed]

/-- If a translate `t +ᵥ Convex.subsetSums V id` contains `0` and is contained in `K`, then Chooser
has a winning strategy in `G(V, K)`. -/
theorem chooserWins_of_vadd_subsetSums {V : Finset E} {K : Set E} {t : E}
    (h0 : (0 : E) ∈ t +ᵥ Convex.subsetSums V id) (hsub : t +ᵥ Convex.subsetSums V id ⊆ K) :
    ∃ C : ChooserStrategy (V : Set E), ChooserWins (V : Set E) K C :=
  (chooserWins_iff_exists_isVClosed (V : Set E) K).mpr
    ⟨t +ᵥ Convex.subsetSums V id, isVClosed_vadd_subsetSums V t, h0, hsub⟩

end Determinacy

/-! ### Non-vacuity witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma linearIndependent_fin_two_pair (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    LinearIndependent ℝ ![ ![a, b], ![c, d] ] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : g 0 * a + g 1 * c = 0 := by
    have h := congrFun hg 0
    simpa [Fin.sum_univ_two] using h
  have h1 : g 0 * b + g 1 * d = 0 := by
    have h := congrFun hg 1
    simpa [Fin.sum_univ_two] using h
  have hg0 : g 0 * (a * d - b * c) = 0 := by linear_combination d * h0 - c * h1
  have hg1 : g 1 * (a * d - b * c) = 0 := by linear_combination -b * h0 + a * h1
  fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet

/-- Non-vacuity witness on `Fin 2 → ℝ`: `{![1, 1], ![1, -1]}` satisfies `IsNonParallel`. -/
theorem isNonParallel_fin_two_witness :
    IsNonParallel ({![1, 1], ![1, -1]} : Set (Fin 2 → ℝ)) := by
  let f : Fin 2 → Fin 2 → ℝ := ![ ![1, 1], ![1, -1] ]
  have himg : f '' Set.univ = ({![1, 1], ![1, -1]} : Set (Fin 2 → ℝ)) := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, f]
    tauto
  rw [← himg]
  refine isNonParallel_image_of_linearIndependent_pair Set.finite_univ fun i _ j _ hij ↦ ?_
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact linearIndependent_fin_two_pair 1 1 1 (-1) (by norm_num)
  · exact linearIndependent_fin_two_pair 1 (-1) 1 1 (by norm_num)
  · exact absurd rfl hij

/-- Non-vacuity witness on `Fin 2 → ℝ`: Chooser wins `G({![1, 1], ![1, -1]}, {x | ∀ i, x i ≤ 1})`
via the translated subset-sum set `(-![1, 1]) +ᵥ subsetSums V id`. -/
theorem chooserWins_fin_two_witness :
    ∃ C : ChooserStrategy ({![1, 1], ![1, -1]} : Set (Fin 2 → ℝ)),
      ChooserWins ({![1, 1], ![1, -1]} : Set (Fin 2 → ℝ))
        {x : Fin 2 → ℝ | ∀ i, x i ≤ 1} C := by
  let V : Finset (Fin 2 → ℝ) := {![1, 1], ![1, -1]}
  have hVcoe : (V : Set (Fin 2 → ℝ)) = {![1, 1], ![1, -1]} := by
    ext x; simp [V]
  have h0 : (0 : Fin 2 → ℝ) ∈ (-![1, 1] : Fin 2 → ℝ) +ᵥ Convex.subsetSums V id := by
    refine ⟨![1, 1], Convex.apply_mem_subsetSums (by simp [V]), ?_⟩
    simp
  have hsub : (-![1, 1] : Fin 2 → ℝ) +ᵥ Convex.subsetSums V id ⊆
      {x : Fin 2 → ℝ | ∀ i, x i ≤ 1} := by
    rintro _ ⟨x, hx, rfl⟩ i
    obtain ⟨W, hWV, rfl⟩ := Convex.mem_subsetSums_iff.mp hx
    have hWsub : ∀ w ∈ W, w = ![1, 1] ∨ w = ![1, -1] := fun w hw ↦ by
      simpa [V] using hWV hw
    have hv01 : (![1, 1] : Fin 2 → ℝ) ≠ ![1, -1] := by
      intro h
      have h1 := congrFun h 1
      norm_num at h1
    have hcases : W = ∅ ∨ W = {![1, 1]} ∨ W = {![1, -1]} ∨ W = {![1, 1], ![1, -1]} := by
      by_cases hA : (![1, 1] : Fin 2 → ℝ) ∈ W <;> by_cases hB : (![1, -1] : Fin 2 → ℝ) ∈ W
      · right; right; right
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hWsub w, fun hw ↦ by rcases hw with rfl | rfl <;> assumption⟩
      · right; left
        ext w; simp only [Finset.mem_singleton]
        exact ⟨fun hw ↦ (hWsub w hw).resolve_right (fun h ↦ hB (h ▸ hw)), fun hw ↦ hw ▸ hA⟩
      · right; right; left
        ext w; simp only [Finset.mem_singleton]
        exact ⟨fun hw ↦ (hWsub w hw).resolve_left (fun h ↦ hA (h ▸ hw)), fun hw ↦ hw ▸ hB⟩
      · left
        ext w; simp only [Finset.notMem_empty, iff_false]
        intro hw
        rcases hWsub w hw with rfl | rfl <;> contradiction
    rcases hcases with rfl | rfl | rfl | rfl <;> fin_cases i <;>
      · simp only [vadd_eq_add, Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair hv01,
          Pi.add_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
          Fin.isValue, Fin.mk_one]
        norm_num
  rw [← hVcoe]
  exact chooserWins_of_vadd_subsetSums h0 hsub

/-- Non-vacuity witness on `Fin 2 → ℝ`: Pusher wins `G({![1, 1], ![1, -1]}, {x | ∀ i, x i ≤ 0})`
by forcing out on the first move with `![1, -1]`. -/
theorem pusherWins_fin_two_witness :
    ∃ P : PusherStrategy ({![1, 1], ![1, -1]} : Set (Fin 2 → ℝ)),
      PusherWins ({![1, 1], ![1, -1]} : Set (Fin 2 → ℝ))
        {x : Fin 2 → ℝ | ∀ i, x i ≤ 0} P := by
  have hplus : (0 : Fin 2 → ℝ) + ![1, -1] ∉ {x : Fin 2 → ℝ | ∀ i, x i ≤ 0} := by
    intro h
    have h0 := h 0
    norm_num at h0
  have hminus : (0 : Fin 2 → ℝ) - ![1, -1] ∉ {x : Fin 2 → ℝ | ∀ i, x i ≤ 0} := by
    intro h
    have h1 := h 1
    norm_num at h1
  have hforce : PusherCanForceOut ({![1, 1], ![1, -1]} : Set (Fin 2 → ℝ))
      {x : Fin 2 → ℝ | ∀ i, x i ≤ 0} 0 :=
    PusherCanForceOut.step (by simp)
      (PusherCanForceOut.base hplus) (PusherCanForceOut.base hminus)
  obtain ⟨P, hP⟩ := exists_pusherWinsFrom_of_pusherCanForceOut hforce
  exact ⟨P, pusherWins_iff.mpr fun C ↦ by simpa [gameState_def] using hP C⟩

end Witnesses

end Papers.arxiv_2512_03273
