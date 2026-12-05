module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, and Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity Under Uncertainty", lipics-mfcs-2025-17, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.17. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_17.Basic

/-!
# Multiplexer Deterministic Complexity Under Uncertainty (Theorem 29)

Formalization of the Boolean multiplexer `MUX_n` on `n + 2^n` variables and its deterministic
query complexity both without and with bounded uncertainty:
- `MuxIdx`, `muxFun`, `exists_resolutions_muxFun_eq`, `hfExt_muxFun_eq_combineU`.
- `complexity_muxFun`: `D(MUX_n) = n + 1`.
- **Theorem 29** (`theorem_29_muxFun_limited`): `D_{u, ≤ k}(MUX_n) = min (2^k + n) (2^n + n)`.
- `complexityU_muxFun`: `D_u(MUX_n) = 2^n + n`.
-/

namespace Papers.lipics_mfcs_2025_17

open Cslib Cslib.Logic.Kleene

public section

/-! ### Multiplexer Function `MUX_n` and Its Hazard-Free Extension -/

/-- Index type for `MUX_n`: `n` selector bits `Sum.inl i` and `2^n` data bits `Sum.inr s`. -/
abbrev MuxIdx (n : ℕ) := Fin n ⊕ BitString n

/-- The Boolean multiplexer `MUX_n` on `n + 2^n` bits: outputs the data bit addressed by the `n`
selector bits. -/
@[expose] def muxFun (n : ℕ) (z : MuxIdx n → Bool) : Bool :=
  z (Sum.inr fun i => z (Sum.inl i))

theorem card_muxIdx (n : ℕ) : Fintype.card (MuxIdx n) = n + 2 ^ n := by
  simp [MuxIdx, BitString]

/-- Characterize resolutions of `MUX_n`: `muxFun n` attains `b` on a resolution of `x` iff some
selector resolution `s ∈ resolutions (x ∘ Sum.inl)` has data value `x (Sum.inr s) ≠ ofBool (!b)`.
-/
theorem exists_resolutions_muxFun_eq (n : ℕ) (x : MuxIdx n → Value) (b : Bool) :
    (∃ y ∈ resolutions x, muxFun n y = b) ↔
      ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ Value.ofBool (!b) := by
  constructor
  · rintro ⟨y, hy, hfy⟩
    refine ⟨fun i => y (Sum.inl i), ?_, ?_⟩
    · rw [mem_resolutions_iff] at hy ⊢
      intro i c hc
      exact hy (Sum.inl i) c hc
    · intro hbad
      rw [mem_resolutions_iff] at hy
      have hyb := hy (Sum.inr fun i => y (Sum.inl i)) (!b) hbad
      rw [muxFun] at hfy
      rw [hfy] at hyb
      cases b <;> cases hyb
  · rintro ⟨s, hs, hne⟩
    let y : MuxIdx n → Bool := fun q =>
      match q with
      | Sum.inl i => s i
      | Sum.inr w => if w = s then b else resolveWith false x (Sum.inr w)
    refine ⟨y, ?_, ?_⟩
    · rw [mem_resolutions_iff] at hs ⊢
      intro q c hqc
      cases q with
      | inl i => exact hs i c hqc
      | inr w =>
        dsimp only [y]
        by_cases hws : w = s
        · subst hws
          simp only [ite_true]
          cases c <;> cases b <;> first | rfl | exact absurd hqc hne
        · simp only [hws, ite_false]
          exact resolveWith_mem_resolutions false x (Sum.inr w) c hqc
    · simp [muxFun, y]

/-- Exact characterization of `hfExt (muxFun n) x` in terms of whether any addressed data bit can
take value `true` or `false`. -/
theorem hfExt_muxFun_eq_combineU (n : ℕ) (x : MuxIdx n → Value) :
    let hasT := ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .false
    let hasF := ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .true
    hfExt (muxFun n) x =
      combineU (if hasT then .true else .false) (if hasF then .false else .true) := by
  dsimp only
  have hT := exists_resolutions_muxFun_eq n x true
  have hF := exists_resolutions_muxFun_eq n x false
  simp only [Bool.not_true, Bool.not_false, Value.ofBool_false, Value.ofBool_true] at hT hF
  have hne : ∃ y, y ∈ resolutions x := ⟨resolveWith false x, resolveWith_mem_resolutions false x⟩
  cases hx : hfExt (muxFun n) x with
  | «true» =>
    have hall := hfExt_eq_true_iff.mp hx
    obtain ⟨y₀, hy₀⟩ := hne
    have ht : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .false :=
      hT.mp ⟨y₀, hy₀, hall y₀ hy₀⟩
    have hf : ¬∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .true := by
      intro h
      obtain ⟨y, hy, hfy⟩ := hF.mpr h
      have := hall y hy
      rw [hfy] at this
      exact absurd this (by decide)
    simp only [ht, ite_true, hf, ite_false, combineU_self]
  | «false» =>
    have hall := hfExt_eq_false_iff.mp hx
    obtain ⟨y₀, hy₀⟩ := hne
    have hf : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .true :=
      hF.mp ⟨y₀, hy₀, hall y₀ hy₀⟩
    have ht : ¬∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .false := by
      intro h
      obtain ⟨y, hy, hfy⟩ := hT.mpr h
      have := hall y hy
      rw [hfy] at this
      exact absurd this (by decide)
    simp only [ht, ite_false, hf, ite_true, combineU_self]
  | unknown =>
    obtain ⟨⟨y₀, hy₀, h₀⟩, ⟨y₁, hy₁, h₁⟩⟩ := hfExt_eq_unknown_iff.mp hx
    have ht : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .false :=
      hT.mp ⟨y₁, hy₁, h₁⟩
    have hf : ∃ s ∈ resolutions (fun i => x (Sum.inl i)), x (Sum.inr s) ≠ .true :=
      hF.mp ⟨y₀, hy₀, h₀⟩
    simp only [ht, ite_true, hf, combineU_true_false]

private def dtQueries {ι : Type*} [DecidableEq ι] :
    DecisionTree ι Bool → (ι → Bool) → Finset ι
  | .leaf _, _ => ∅
  | .node i t₀ t₁, z => insert i (if z i then dtQueries t₁ z else dtQueries t₀ z)

private theorem mem_dtQueries_of_eval_ne {ι : Type*} [DecidableEq ι]
    (t : DecisionTree ι Bool) (z : ι → Bool) (q : ι)
    (hne : t.eval (Function.update z q (!z q)) ≠ t.eval z) :
    q ∈ dtQueries t z := by
  induction t with
  | leaf b => exact absurd rfl hne
  | node i t₀ t₁ ih₀ ih₁ =>
    by_cases hqi : q = i
    · subst hqi
      simp [dtQueries]
    · have hupd : Function.update z q (!z q) i = z i := Function.update_of_ne (Ne.symm hqi) _ _
      cases hzi : z i
      · simp only [DecisionTree.eval, hupd, hzi] at hne
        simp [dtQueries, hzi, ih₀ hne]
      · simp only [DecisionTree.eval, hupd, hzi] at hne
        simp [dtQueries, hzi, ih₁ hne]

private theorem card_dtQueries_le_depth {ι : Type*} [DecidableEq ι] (t : DecisionTree ι Bool)
    (z : ι → Bool) : (dtQueries t z).card ≤ t.depth := by
  induction t with
  | leaf _ => simp [dtQueries, DecisionTree.depth]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hzi : z i <;> simp only [dtQueries, hzi, Bool.false_eq_true, ite_false, ite_true,
      DecisionTree.depth]
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · exact (Finset.card_insert_le _ _).trans (by omega)

private def graftBoolList {ι : Type*} [DecidableEq ι] :
    List ι → ((ι → Bool) → DecisionTree ι Bool) → (ι → Bool) → DecisionTree ι Bool
  | [], k, a => k a
  | i :: l, k, a =>
    .node i (graftBoolList l k (Function.update a i false))
      (graftBoolList l k (Function.update a i true))

private theorem eval_graftBoolList {ι : Type*} [DecidableEq ι] (l : List ι)
    (k : (ι → Bool) → DecisionTree ι Bool) (a z : ι → Bool) :
    (graftBoolList l k a).eval z = (k fun j => if j ∈ l then z j else a j).eval z := by
  induction l generalizing a with
  | nil => simp [graftBoolList]
  | cons i l ih =>
    have hstep : (graftBoolList (i :: l) k a).eval z =
        (graftBoolList l k (Function.update a i (z i))).eval z := by
      cases hz : z i <;> simp [graftBoolList, hz]
    rw [hstep, ih]
    congr 2
    funext j
    by_cases hjl : j ∈ l
    · simp [hjl]
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hjl, hji]

private theorem depth_graftBoolList_le {ι : Type*} [DecidableEq ι] (l : List ι)
    (k : (ι → Bool) → DecisionTree ι Bool) (a : ι → Bool) {d : ℕ}
    (hk : ∀ b, (k b).depth ≤ d) : (graftBoolList l k a).depth ≤ l.length + d := by
  induction l generalizing a with
  | nil => simpa [graftBoolList] using hk a
  | cons i l ih =>
    simp only [graftBoolList, DecisionTree.depth, List.length_cons]
    have h0 := ih (Function.update a i false)
    have h1 := ih (Function.update a i true)
    omega

/-- Classical decision tree complexity `D(MUX_n) = n + 1`. -/
theorem complexity_muxFun (n : ℕ) : DecisionTree.complexity (muxFun n) = n + 1 := by
  apply le_antisymm
  · let sels : List (MuxIdx n) := (List.finRange n).map Sum.inl
    let leafTree : (MuxIdx n → Bool) → DecisionTree (MuxIdx n) Bool := fun a =>
      .node (Sum.inr fun i => a (Sum.inl i)) (.leaf false) (.leaf true)
    let T := graftBoolList sels leafTree (fun _ => false)
    have hcomp : T.Computes (muxFun n) := fun z => by
      rw [eval_graftBoolList]
      dsimp only [leafTree]
      have him : ∀ i : Fin n, (Sum.inl i : MuxIdx n) ∈ sels := fun i =>
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      simp only [him, ite_true]
      cases hz : z (Sum.inr fun i => z (Sum.inl i)) <;> simp [DecisionTree.eval, muxFun, hz]
    have hdepth : T.depth ≤ n + 1 := by
      have hleaf : ∀ a, (leafTree a).depth ≤ 1 := fun _ => by simp [leafTree, DecisionTree.depth]
      simpa [sels] using depth_graftBoolList_le sels leafTree (fun _ => false) hleaf
    exact (DecisionTree.complexity_le_depth hcomp).trans hdepth
  · rw [DecisionTree.le_complexity_iff]
    intro t ht
    let z₀ : MuxIdx n → Bool := fun q =>
      match q with
      | Sum.inl _ => false
      | Sum.inr w => decide (w = fun _ => false)
    let S : Finset (MuxIdx n) :=
      insert (Sum.inr (fun _ => false)) (Finset.univ.image Sum.inl)
    have hcard : S.card = n + 1 := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_univ, Fintype.card_fin]
    have hsub : S ⊆ dtQueries t z₀ := by
      intro q hq
      apply mem_dtQueries_of_eval_ne t z₀ q
      rw [ht, ht]
      have hz₀ : muxFun n z₀ = true := by simp [muxFun, z₀]
      rw [hz₀]
      rcases Finset.mem_insert.mp hq with rfl | himg
      · have hval : muxFun n (Function.update z₀ (Sum.inr fun _ => false)
            (!z₀ (Sum.inr fun _ => false))) = false := by
          dsimp only [muxFun]
          have hsel : (fun i : Fin n =>
              Function.update z₀ (Sum.inr fun _ => false)
                (!z₀ (Sum.inr fun _ => false)) (Sum.inl i)) = fun _ => false := by
            funext i
            rw [Function.update_of_ne (by simp)]
          rw [hsel, Function.update_self]
          simp [z₀]
        rw [hval]; decide
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
        have hval : muxFun n (Function.update z₀ (Sum.inl i) (!z₀ (Sum.inl i))) = false := by
          dsimp only [muxFun]
          rw [Function.update_of_ne (by simp)]
          simp only [z₀, decide_eq_false_iff_not]
          intro h
          have hi := congrFun h i
          simp at hi
        rw [hval]; decide
    calc
      n + 1 = S.card := hcard.symm
      _ ≤ (dtQueries t z₀).card := Finset.card_le_card hsub
      _ ≤ t.depth := card_dtQueries_le_depth t z₀

/-! ### Theorem 29: Limited-Uncertainty Deterministic Complexity `D_{u, ≤ k}(MUX_n)` -/

theorem card_resolutions_eq_two_pow (n : ℕ) (r : Fin n → Value) :
    (Finset.univ.filter fun s : BitString n => s ∈ resolutions r).card = 2 ^ numUnknown r := by
  classical
  let U : Finset (Fin n) := Finset.univ.filter fun i => r i = .unknown
  have hU : U.card = numUnknown r := (numUnknown_eq_card r).symm
  let S : Finset (BitString n) := Finset.univ.filter fun s => s ∈ resolutions r
  let f : {s : BitString n // s ∈ S} → (↑U → Bool) := fun s i => s.1 i.1
  let g : (↑U → Bool) → {s : BitString n // s ∈ S} := fun v =>
    ⟨fun i => if h : i ∈ U then v ⟨i, h⟩ else resolveWith false r i, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mem_resolutions_iff]
      intro i b hri
      have hiU : i ∉ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hri]; cases b <;> decide
      simp only [hiU, dite_false]
      exact resolveWith_mem_resolutions false r i b hri⟩
  have hfg : Function.LeftInverse g f := by
    intro ⟨s, hs⟩
    apply Subtype.ext
    funext i
    dsimp only [g, f]
    by_cases hiU : i ∈ U
    · simp [hiU]
    · simp only [hiU, dite_false]
      have hne : r i ≠ .unknown := by simpa [U] using hiU
      have hsres : s ∈ resolutions r := (Finset.mem_filter.mp hs).2
      rw [mem_resolutions_iff] at hsres
      cases hri : r i with
      | «false» =>
        have h1 := hsres i false hri
        have h2 := resolveWith_mem_resolutions false r i false hri
        exact h2.trans h1.symm
      | «true» =>
        have h1 := hsres i true hri
        have h2 := resolveWith_mem_resolutions false r i true hri
        exact h2.trans h1.symm
      | unknown => exact absurd hri hne
  have hgf : Function.RightInverse g f := by
    intro v
    funext ⟨i, hi⟩
    simp [f, g, hi]
  let e : {s : BitString n // s ∈ S} ≃ (↑U → Bool) := ⟨f, g, hfg, hgf⟩
  have hcard : Fintype.card {s : BitString n // s ∈ S} = Fintype.card (↑U → Bool) :=
    Fintype.card_congr e
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, hU] using hcard

private theorem card_filter_false_eq_two_pow (n : ℕ) (F : Finset (Fin n)) :
    (Finset.univ.filter fun w : BitString n => ∀ i ∈ F, w i = false).card =
      2 ^ (n - F.card) := by
  classical
  let r : Fin n → Value := fun i => if i ∈ F then .false else .unknown
  have hfilt : (Finset.univ.filter fun w : BitString n => ∀ i ∈ F, w i = false) =
      (Finset.univ.filter fun w : BitString n => w ∈ resolutions r) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_resolutions_iff]
    constructor
    · intro hw i b hri
      by_cases hiF : i ∈ F
      · simp only [r, hiF, ite_true] at hri
        cases b
        · exact hw i hiF
        · exact absurd hri (by decide)
      · simp only [r, hiF, ite_false] at hri
        cases b <;> exact absurd hri (by decide)
    · intro hw i hiF
      exact hw i false (by simp [r, hiF])
  have hunk : numUnknown r = n - F.card := by
    rw [numUnknown_eq_card]
    have heq : (Finset.univ.filter fun i : Fin n => r i = .unknown) = Fᶜ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, r]
      by_cases hiF : i ∈ F <;> simp [hiF]
    rw [heq, Finset.card_compl, Fintype.card_fin]
  rw [hfilt, card_resolutions_eq_two_pow, hunk]

private theorem add_le_two_pow_add (m r : ℕ) : 2 ^ m + r ≤ 2 ^ (m + r) := by
  have h1 : 1 + r ≤ 2 ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.pow_succ]
      omega
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [Nat.pow_add]
  nlinarith

private theorem le_two_pow_pred {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one]
  have h := add_le_two_pow_add 0 k
  simpa [Nat.add_comm] using h

/-- **Theorem 29**: On inputs with at most `k` unknown bits, the deterministic u-query complexity
of `MUX_n` is exactly `min (2^k + n) (2^n + n)`. -/
theorem theorem_29_muxFun_limited (n k : ℕ) :
    complexityUOn k (muxFun n) = min (2 ^ k + n) (2 ^ n + n) := by
  classical
  let m := min k n
  have hmin : min (2 ^ k + n) (2 ^ n + n) = 2 ^ m + n := by
    dsimp only [m]
    by_cases hkn : k ≤ n
    · have hpow : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
      simp [min_eq_left hkn, min_eq_left (Nat.add_le_add_right hpow n)]
    · have hnk : n ≤ k := Nat.le_of_not_ge hkn
      have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hnk
      simp [min_eq_right hnk, min_eq_right (Nat.add_le_add_right hpow n)]
  rw [hmin]
  apply le_antisymm
  · -- Upper bound: query all `n` selectors; if `numUnknown r ≤ k`, query the `2^(numUnknown r)`
    -- consistent data bits and output `hfExt (muxFun n)` from the observed values.
    let sels : List (MuxIdx n) := (List.finRange n).map Sum.inl
    let dataTree : (MuxIdx n → Value) → TernaryTree (MuxIdx n) Value := fun a =>
      let r : Fin n → Value := fun i => a (Sum.inl i)
      if numUnknown r ≤ k then
        let R : Finset (BitString n) := Finset.univ.filter fun s => s ∈ resolutions r
        TernaryTree.graft (R.toList.map Sum.inr)
          (fun b => .leaf (hfExt (muxFun n) b)) a
      else .leaf .unknown
    let T := TernaryTree.graft sels dataTree (fun _ => .false)
    have hcomp : T.ComputesOn {x | numUnknown x ≤ k} (hfExt (muxFun n)) := by
      intro x hx
      rw [TernaryTree.eval_graft]
      have him : ∀ i : Fin n, (Sum.inl i : MuxIdx n) ∈ sels := fun i =>
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have hunk_r : numUnknown (fun i : Fin n => x (Sum.inl i)) ≤ k := by
        rw [numUnknown_eq_card]
        calc
          (Finset.univ.filter fun i : Fin n => x (Sum.inl i) = .unknown).card
              = ((Finset.univ.filter fun i : Fin n => x (Sum.inl i) = .unknown).image
                  Sum.inl).card :=
                (Finset.card_image_of_injective _ Sum.inl_injective).symm
          _ ≤ (Finset.univ.filter fun q : MuxIdx n => x q = .unknown).card := by
                refine Finset.card_le_card fun q hq => ?_
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact hi
          _ = numUnknown x := (numUnknown_eq_card x).symm
          _ ≤ k := hx
      dsimp only [dataTree]
      simp only [him, ite_true, hunk_r, TernaryTree.eval_graft, TernaryTree.eval_leaf]
      rw [hfExt_muxFun_eq_combineU, hfExt_muxFun_eq_combineU]
      have hnot_inl : ∀ i : Fin n,
          (Sum.inl i : MuxIdx n) ∉
            (Finset.univ.filter fun s : BitString n =>
              s ∈ resolutions fun j => x (Sum.inl j)).toList.map Sum.inr := fun _ => by simp
      simp only [hnot_inl, ite_false, him, ite_true]
      congr 1
      · refine if_congr (exists_congr fun s => and_congr_right fun hs => ?_) rfl rfl
        have hmem : (Sum.inr s : MuxIdx n) ∈
            (Finset.univ.filter fun u : BitString n =>
              u ∈ resolutions fun j => x (Sum.inl j)).toList.map Sum.inr :=
          List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hs⟩),
            rfl⟩
        simp only [hmem, ite_true]
      · refine if_congr (exists_congr fun s => and_congr_right fun hs => ?_) rfl rfl
        have hmem : (Sum.inr s : MuxIdx n) ∈
            (Finset.univ.filter fun u : BitString n =>
              u ∈ resolutions fun j => x (Sum.inl j)).toList.map Sum.inr :=
          List.mem_map.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hs⟩),
            rfl⟩
        simp only [hmem, ite_true]
    have hdepth : T.depth ≤ 2 ^ m + n := by
      have hleaf : ∀ a, (dataTree a).depth ≤ 2 ^ m := fun a => by
        dsimp only [dataTree]
        split_ifs with hk
        · have hle : (TernaryTree.graft
              ((Finset.univ.filter fun s => s ∈ resolutions (fun i => a (Sum.inl i))).toList.map
                Sum.inr) (fun b => .leaf (hfExt (muxFun n) b)) a).depth ≤
              ((Finset.univ.filter fun s => s ∈ resolutions (fun i => a (Sum.inl i))).toList.map
                Sum.inr).length + 0 :=
            TernaryTree.depth_graft_le _ _ _ (fun _ => by simp [TernaryTree.depth_leaf])
          rw [Nat.add_zero, List.length_map, Finset.length_toList,
            card_resolutions_eq_two_pow] at hle
          have hunk_le_m : numUnknown (fun i => a (Sum.inl i)) ≤ m :=
            le_min hk (by simpa using numUnknown_le_card (fun i : Fin n => a (Sum.inl i)))
          exact hle.trans (Nat.pow_le_pow_right (by decide) hunk_le_m)
        · simp [TernaryTree.depth_leaf]
      have h := TernaryTree.depth_graft_le sels dataTree (fun _ => .false) hleaf
      simp only [sels, List.length_map, List.length_finRange] at h
      dsimp only [T, sels]
      omega
    exact (complexityUOn_le_depth hcomp).trans hdepth
  · -- Lower bound: adversary answering `.unknown` for the first `m` selector queries, `.false`
    -- for remaining selector queries, `.true` for the first `2^n - 1` data queries, and `.false`
    -- for the final `2^n`-th data query.
    rw [le_complexityUOn_iff]
    intro t ht
    have hadv : ∀ (t : TernaryTree (MuxIdx n) Value)
        (S : Finset (Fin n)) (D : Finset (BitString n))
        (a : Fin n → Value) (dVal : BitString n → Value),
        (S.filter fun i => a i = .unknown).card = min S.card m →
        (∀ i ∈ S, a i = .unknown ∨ a i = .false) →
        (D.card < 2 ^ n → ∀ w ∈ D, dVal w = .true) →
        (D.card = 2 ^ n → ∃ w₀ : BitString n, dVal w₀ = .false ∧ ∀ w, w ≠ w₀ → dVal w = .true) →
        (∀ x : MuxIdx n → Value, numUnknown x ≤ k →
          (∀ i ∈ S, x (Sum.inl i) = a i) → (∀ w ∈ D, x (Sum.inr w) = dVal w) →
          t.eval x = hfExt (muxFun n) x) →
        2 ^ m + n ≤ S.card + D.card + t.depth := by
      intro t
      induction t with
      | leaf v =>
        intro S D a dVal hSu hSv hDlt hDeq hcomp
        simp only [TernaryTree.depth_leaf, Nat.add_zero]
        by_contra hlt
        push Not at hlt
        have hDle : D.card ≤ 2 ^ n := by
          simpa [BitString] using D.card_le_univ
        rcases hDle.lt_or_eq with hDstrict | hDfull
        · -- Subcase B: `D.card < 2 ^ n`, so all queried data bits are `.true`.
          have hallT := hDlt hDstrict
          let F : Finset (Fin n) := S.filter fun i => a i = .false
          let U : Finset (Fin n) := S.filter fun i => a i = .unknown
          have hFU_disj : Disjoint F U := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by
            rw [h1] at h2; exact absurd h2 (by decide)
          have hFU_union : F ∪ U = S := by
            ext i
            simp only [F, U, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hi
              rcases hSv i hi with hu | hf
              · exact Or.inr ⟨hi, hu⟩
              · exact Or.inl ⟨hi, hf⟩
          have hFcard : F.card + min S.card m = S.card := by
            have := Finset.card_union_of_disjoint hFU_disj
            rw [hFU_union] at this
            rw [← hSu]
            exact this.symm
          let C : Finset (BitString n) :=
            Finset.univ.filter fun w : BitString n => ∀ i ∈ F, w i = false
          have hCcard : C.card = 2 ^ (n - F.card) := card_filter_false_eq_two_pow n F
          have hDltC : D.card < C.card := by
            rw [hCcard]
            by_cases hSm : S.card ≤ m
            · have hF0 : F.card = 0 := by omega
              simpa [hF0] using hDstrict
            · have hSle : S.card ≤ n := by simpa using S.card_le_univ
              have hFval : F.card = S.card - m := by omega
              have hsub : n - F.card = m + (n - S.card) := by omega
              rw [hsub]
              have hpow := add_le_two_pow_add m (n - S.card)
              omega
          have hnot_sub : ¬(C ⊆ D) := fun hsub =>
            (Finset.card_le_card hsub).not_gt hDltC
          obtain ⟨w₀, hw₀C, hw₀D⟩ := Finset.not_subset.mp hnot_sub
          have hw₀F : ∀ i ∈ F, w₀ i = false := (Finset.mem_filter.mp hw₀C).2
          let x₁ : MuxIdx n → Value := fun q =>
            match q with
            | Sum.inl i => if i ∈ S then a i else Value.ofBool (w₀ i)
            | Sum.inr _ => .true
          let x₀ : MuxIdx n → Value := fun q =>
            match q with
            | Sum.inl i => if i ∈ S then a i else Value.ofBool (w₀ i)
            | Sum.inr w => if w = w₀ then .false else .true
          have hunk_sel : ∀ (x : MuxIdx n → Value),
              (∀ i, x (Sum.inl i) = if i ∈ S then a i else Value.ofBool (w₀ i)) →
              (∀ w, x (Sum.inr w) ≠ .unknown) → numUnknown x ≤ k := by
            intro x hxinl hxinr
            rw [numUnknown_eq_card]
            have hfilt : (Finset.univ.filter fun q : MuxIdx n => x q = .unknown) =
                U.image Sum.inl := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, U]
              cases q with
              | inl i =>
                rw [hxinl i]
                constructor
                · intro h
                  by_cases hiS : i ∈ S
                  · simp only [hiS, ite_true] at h
                    exact ⟨i, ⟨hiS, h⟩, rfl⟩
                  · simp only [hiS, ite_false] at h
                    cases hwi : w₀ i <;> rw [hwi] at h <;> exact absurd h (by decide)
                · rintro ⟨j, ⟨hjS, hja⟩, hji⟩
                  have heq : j = i := Sum.inl.inj hji
                  subst heq
                  simp [hjS, hja]
              | inr w =>
                simp [hxinr w]
            rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective]
            change (S.filter fun i => a i = .unknown).card ≤ k
            rw [hSu]
            exact (min_le_right _ _).trans (min_le_left _ _)
          have hx₁_unk : numUnknown x₁ ≤ k :=
            hunk_sel x₁ (fun _ => rfl) (fun _ => Value.noConfusion)
          have hx₀_unk : numUnknown x₀ ≤ k :=
            hunk_sel x₀ (fun _ => rfl) (fun w => by
              dsimp only [x₀]; split_ifs <;> exact Value.noConfusion)
          have hx₁_ev : v = hfExt (muxFun n) x₁ :=
            hcomp x₁ hx₁_unk (fun i hi => by simp [x₁, hi])
              (fun w hw => by simp [x₁, hallT w hw])
          have hx₀_ev : v = hfExt (muxFun n) x₀ :=
            hcomp x₀ hx₀_unk (fun i hi => by simp [x₀, hi]) (fun w hw => by
              have hne : w ≠ w₀ := fun h => hw₀D (h ▸ hw)
              simp [x₀, hne, hallT w hw])
          have hhf₁ : hfExt (muxFun n) x₁ = .true := by
            rw [hfExt_muxFun_eq_combineU]
            have hT : ∃ s ∈ resolutions (fun i => x₁ (Sum.inl i)), x₁ (Sum.inr s) ≠ .false :=
              ⟨resolveWith false (fun i => x₁ (Sum.inl i)),
                resolveWith_mem_resolutions false _, Value.noConfusion⟩
            have hF : ¬∃ s ∈ resolutions (fun i => x₁ (Sum.inl i)), x₁ (Sum.inr s) ≠ .true := by
              rintro ⟨s, _, hs⟩; exact hs rfl
            simp only [hT, ite_true, hF, ite_false, combineU_self]
          have hw₀_res : w₀ ∈ resolutions (fun i => x₀ (Sum.inl i)) := by
            rw [mem_resolutions_iff]
            intro i b hxi
            dsimp only [x₀] at hxi
            by_cases hiS : i ∈ S
            · simp only [hiS, ite_true] at hxi
              rcases hSv i hiS with hu | hf
              · rw [hu] at hxi; cases b <;> exact absurd hxi (by decide)
              · rw [hf] at hxi
                cases b
                · exact hw₀F i (Finset.mem_filter.mpr ⟨hiS, hf⟩)
                · exact absurd hxi (by decide)
            · simp only [hiS, ite_false] at hxi
              cases hwi : w₀ i <;> cases b <;> simp [hwi] at hxi ⊢
          have hhf₀ : hfExt (muxFun n) x₀ ≠ .true := by
            intro htr
            rw [hfExt_eq_true_iff] at htr
            have hF : ∃ s ∈ resolutions (fun i => x₀ (Sum.inl i)), x₀ (Sum.inr s) ≠ .true :=
              ⟨w₀, hw₀_res, by simp [x₀]⟩
            obtain ⟨y, hy, hfy⟩ := (exists_resolutions_muxFun_eq n x₀ false).mpr hF
            have := htr y hy
            rw [hfy] at this
            exact absurd this (by decide)
          exact hhf₀ (hx₀_ev.symm.trans (hx₁_ev.trans hhf₁))
        · -- Subcase A: `D.card = 2 ^ n`.
          have hmn : m = n := by
            have hmle : m ≤ n := min_le_right k n
            by_contra hne
            have hmlt : m < n := lt_of_le_of_ne hmle hne
            have h1 : 1 ≤ n := by omega
            have hpow1 : 2 ^ m ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have hpow2 : n ≤ 2 ^ (n - 1) := le_two_pow_pred h1
            have h2n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
              obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
              rw [hr, Nat.succ_sub_one, Nat.pow_succ]
              omega
            omega
          have hSlt : S.card < n := by omega
          have hS_not_univ : S ≠ Finset.univ := fun h => by
            have := congrArg Finset.card h
            rw [Finset.card_univ, Fintype.card_fin] at this
            omega
          obtain ⟨i₀, hi₀S⟩ : ∃ i₀ : Fin n, i₀ ∉ S := by
            by_contra hall
            push Not at hall
            exact hS_not_univ (Finset.eq_univ_iff_forall.mpr hall)
          have hSallU : ∀ i ∈ S, a i = .unknown := by
            have hcardU : (S.filter fun i => a i = .unknown).card = S.card := by
              rw [hSu, min_eq_left (by omega)]
            have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) hcardU.ge
            intro i hi
            have hi' : i ∈ S.filter (fun j => a j = .unknown) := heq.symm ▸ hi
            exact (Finset.mem_filter.mp hi').2
          obtain ⟨w₀, hw₀_f, hw₀_t⟩ := hDeq hDfull
          have hd_ne_u : ∀ w, dVal w ≠ .unknown := fun w => by
            by_cases hw : w = w₀
            · subst hw; rw [hw₀_f]; decide
            · rw [hw₀_t w hw]; decide
          let x_in : MuxIdx n → Value := fun q =>
            match q with
            | Sum.inl i => if i ∈ S then .unknown else Value.ofBool (w₀ i)
            | Sum.inr w => dVal w
          let x_out : MuxIdx n → Value := fun q =>
            match q with
            | Sum.inl i =>
              if i ∈ S then .unknown
              else if i = i₀ then Value.ofBool (!(w₀ i₀)) else Value.ofBool (w₀ i)
            | Sum.inr w => dVal w
          have hunk_both : ∀ (x : MuxIdx n → Value),
              (∀ i, (x (Sum.inl i) = .unknown) ↔ i ∈ S) →
              (∀ w, x (Sum.inr w) ≠ .unknown) → numUnknown x ≤ k := by
            intro x hxinl hxinr
            rw [numUnknown_eq_card]
            have hfilt : (Finset.univ.filter fun q : MuxIdx n => x q = .unknown) =
                S.image Sum.inl := by
              ext q
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              cases q with
              | inl i =>
                rw [hxinl i]
                exact ⟨fun hi => ⟨i, hi, rfl⟩, fun ⟨j, hj, hji⟩ => Sum.inl.inj hji ▸ hj⟩
              | inr w => simp [hxinr w]
            rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective]
            have hmk : m ≤ k := min_le_left k n
            omega
          have hx_in_unk : numUnknown x_in ≤ k :=
            hunk_both x_in
              (fun i => by
                dsimp only [x_in]
                by_cases hi : i ∈ S
                · simp [hi]
                · simp only [hi, ite_false, iff_false]; cases w₀ i <;> decide)
              hd_ne_u
          have hx_out_unk : numUnknown x_out ≤ k :=
            hunk_both x_out
              (fun i => by
                dsimp only [x_out]
                by_cases hi : i ∈ S
                · simp [hi]
                · simp only [hi, ite_false, iff_false]
                  split_ifs <;> first | (cases w₀ i <;> decide) | (cases w₀ i₀ <;> decide))
              hd_ne_u
          have h_in_ev : v = hfExt (muxFun n) x_in :=
            hcomp x_in hx_in_unk (fun i hi => by simp [x_in, hi, hSallU i hi]) (fun _ _ => rfl)
          have h_out_ev : v = hfExt (muxFun n) x_out :=
            hcomp x_out hx_out_unk (fun i hi => by simp [x_out, hi, hSallU i hi]) (fun _ _ => rfl)
          have hhf_out : hfExt (muxFun n) x_out = .true := by
            rw [hfExt_muxFun_eq_combineU]
            have hne_w₀ : ∀ s ∈ resolutions (fun i => x_out (Sum.inl i)), s ≠ w₀ := by
              intro s hs heq
              rw [heq, mem_resolutions_iff] at hs
              have hval : x_out (Sum.inl i₀) = Value.ofBool (!(w₀ i₀)) := by
                simp [x_out, hi₀S]
              have hs0 := hs i₀ (!(w₀ i₀)) hval
              cases hw : w₀ i₀ <;> simp [hw] at hs0
            have hT : ∃ s ∈ resolutions (fun i => x_out (Sum.inl i)),
                x_out (Sum.inr s) ≠ .false := by
              let s := resolveWith false (fun i => x_out (Sum.inl i))
              have hs : s ∈ resolutions (fun i => x_out (Sum.inl i)) :=
                resolveWith_mem_resolutions false _
              exact ⟨s, hs, by dsimp only [x_out]; rw [hw₀_t s (hne_w₀ s hs)]; decide⟩
            have hF : ¬∃ s ∈ resolutions (fun i => x_out (Sum.inl i)),
                x_out (Sum.inr s) ≠ .true := by
              rintro ⟨s, hs, hne⟩
              exact hne (hw₀_t s (hne_w₀ s hs))
            simp only [hT, ite_true, hF, ite_false, combineU_self]
          have hw₀_in : w₀ ∈ resolutions (fun i => x_in (Sum.inl i)) := by
            rw [mem_resolutions_iff]
            intro i b hxi
            dsimp only [x_in] at hxi
            by_cases hi : i ∈ S
            · simp only [hi, ite_true] at hxi
              cases b <;> exact absurd hxi (by decide)
            · simp only [hi, ite_false] at hxi
              cases hwi : w₀ i <;> cases b <;> simp [hwi] at hxi ⊢
          have hhf_in : hfExt (muxFun n) x_in ≠ .true := by
            intro htr
            rw [hfExt_eq_true_iff] at htr
            have hF : ∃ s ∈ resolutions (fun i => x_in (Sum.inl i)),
                x_in (Sum.inr s) ≠ .true := ⟨w₀, hw₀_in, by simp [x_in, hw₀_f]⟩
            obtain ⟨y, hy, hfy⟩ := (exists_resolutions_muxFun_eq n x_in false).mpr hF
            have := htr y hy
            rw [hfy] at this
            exact absurd this (by decide)
          exact hhf_in (h_in_ev.symm.trans (h_out_ev.trans hhf_out))
      | node q t₀ t₁ tᵤ ih₀ ih₁ ihᵤ =>
        intro S D a dVal hSu hSv hDlt hDeq hcomp
        rw [TernaryTree.depth_node]
        cases q with
        | inl i =>
          by_cases hiS : i ∈ S
          · rcases hSv i hiS with hu | hf
            · have h := ihᵤ S D a dVal hSu hSv hDlt hDeq (fun x hx hS hD => by
                have hev := hcomp x hx hS hD
                have hxi : x (Sum.inl i) = .unknown := (hS i hiS).trans hu
                simpa [TernaryTree.eval_node, hxi] using hev)
              omega
            · have h := ih₀ S D a dVal hSu hSv hDlt hDeq (fun x hx hS hD => by
                have hev := hcomp x hx hS hD
                have hxi : x (Sum.inl i) = .false := (hS i hiS).trans hf
                simpa [TernaryTree.eval_node, hxi] using hev)
              omega
          · by_cases hSm : S.card < m
            · let S' := insert i S
              let a' := Function.update a i .unknown
              have hcardS' : S'.card = S.card + 1 := Finset.card_insert_of_notMem hiS
              have hSu' : (S'.filter fun j => a' j = .unknown).card = min S'.card m := by
                have hfilt : (S'.filter fun j => a' j = .unknown) =
                    insert i (S.filter fun j => a j = .unknown) := by
                  ext j
                  simp only [S', a', Finset.mem_filter, Finset.mem_insert]
                  by_cases hji : j = i
                  · subst hji; simp
                  · simp [hji]
                rw [hfilt, Finset.card_insert_of_notMem (fun h => hiS (Finset.mem_filter.mp h).1),
                  hSu, hcardS']
                omega
              have hSv' : ∀ j ∈ S', a' j = .unknown ∨ a' j = .false := by
                intro j hj
                rcases Finset.mem_insert.mp hj with rfl | hjS
                · exact Or.inl (Function.update_self _ _ _)
                · have hne : j ≠ i := fun h => hiS (h ▸ hjS)
                  simpa [a', Function.update_of_ne hne] using hSv j hjS
              have h := ihᵤ S' D a' dVal hSu' hSv' hDlt hDeq (fun x hx hS' hD => by
                have hxi : x (Sum.inl i) = .unknown := by
                  simpa [a'] using hS' i (Finset.mem_insert_self i S)
                have hS : ∀ j ∈ S, x (Sum.inl j) = a j := fun j hj => by
                  have hne : j ≠ i := fun h => hiS (h ▸ hj)
                  simpa [a', hne] using hS' j (Finset.mem_insert_of_mem hj)
                have hev := hcomp x hx hS hD
                simpa [TernaryTree.eval_node, hxi] using hev)
              rw [hcardS'] at h
              omega
            · let S' := insert i S
              let a' := Function.update a i .false
              have hcardS' : S'.card = S.card + 1 := Finset.card_insert_of_notMem hiS
              have hSu' : (S'.filter fun j => a' j = .unknown).card = min S'.card m := by
                have hfilt : (S'.filter fun j => a' j = .unknown) =
                    S.filter fun j => a j = .unknown := by
                  ext j
                  simp only [S', a', Finset.mem_filter, Finset.mem_insert]
                  by_cases hji : j = i
                  · subst hji; simp [hiS]
                  · simp [hji]
                rw [hfilt, hSu, hcardS']
                omega
              have hSv' : ∀ j ∈ S', a' j = .unknown ∨ a' j = .false := by
                intro j hj
                rcases Finset.mem_insert.mp hj with rfl | hjS
                · exact Or.inr (Function.update_self _ _ _)
                · have hne : j ≠ i := fun h => hiS (h ▸ hjS)
                  simpa [a', Function.update_of_ne hne] using hSv j hjS
              have h := ih₀ S' D a' dVal hSu' hSv' hDlt hDeq (fun x hx hS' hD => by
                have hxi : x (Sum.inl i) = .false := by
                  simpa [a'] using hS' i (Finset.mem_insert_self i S)
                have hS : ∀ j ∈ S, x (Sum.inl j) = a j := fun j hj => by
                  have hne : j ≠ i := fun h => hiS (h ▸ hj)
                  simpa [a', hne] using hS' j (Finset.mem_insert_of_mem hj)
                have hev := hcomp x hx hS hD
                simpa [TernaryTree.eval_node, hxi] using hev)
              rw [hcardS'] at h
              omega
        | inr w =>
          by_cases hwD : w ∈ D
          · cases hdw : dVal w with
            | «false» =>
              have h := ih₀ S D a dVal hSu hSv hDlt hDeq (fun x hx hS hD => by
                have hev := hcomp x hx hS hD
                have hxw : x (Sum.inr w) = .false := (hD w hwD).trans hdw
                simpa [TernaryTree.eval_node, hxw] using hev)
              omega
            | «true» =>
              have h := ih₁ S D a dVal hSu hSv hDlt hDeq (fun x hx hS hD => by
                have hev := hcomp x hx hS hD
                have hxw : x (Sum.inr w) = .true := (hD w hwD).trans hdw
                simpa [TernaryTree.eval_node, hxw] using hev)
              omega
            | unknown =>
              have h := ihᵤ S D a dVal hSu hSv hDlt hDeq (fun x hx hS hD => by
                have hev := hcomp x hx hS hD
                have hxw : x (Sum.inr w) = .unknown := (hD w hwD).trans hdw
                simpa [TernaryTree.eval_node, hxw] using hev)
              omega
          · have hDlt_full : D.card < 2 ^ n := by
              have hne : D ≠ Finset.univ := fun h => hwD (h ▸ Finset.mem_univ w)
              have hlt' : D.card < (Finset.univ : Finset (BitString n)).card :=
                Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
              simpa [BitString] using hlt'
            have hallT := hDlt hDlt_full
            let D' := insert w D
            have hcardD' : D'.card = D.card + 1 := Finset.card_insert_of_notMem hwD
            by_cases hlast : D.card + 1 < 2 ^ n
            · let dVal' := Function.update dVal w .true
              have hDlt' : D'.card < 2 ^ n → ∀ u ∈ D', dVal' u = .true := by
                intro _ u hu
                rcases Finset.mem_insert.mp hu with rfl | huD
                · exact Function.update_self _ _ _
                · have hne : u ≠ w := fun h => hwD (h ▸ huD)
                  dsimp only [dVal']
                  rw [Function.update_of_ne hne]
                  exact hallT u huD
              have hDeq' : D'.card = 2 ^ n →
                  ∃ w₀, dVal' w₀ = .false ∧ ∀ u, u ≠ w₀ → dVal' u = .true := fun h => by
                omega
              have h := ih₁ S D' a dVal' hSu hSv hDlt' hDeq' (fun x hx hS hD' => by
                have hxw : x (Sum.inr w) = .true := by
                  simpa [dVal'] using hD' w (Finset.mem_insert_self w D)
                have hD : ∀ u ∈ D, x (Sum.inr u) = dVal u := fun u hu => by
                  have hne : u ≠ w := fun h => hwD (h ▸ hu)
                  have hu' := hD' u (Finset.mem_insert_of_mem hu)
                  dsimp only [dVal'] at hu'
                  rwa [Function.update_of_ne hne] at hu'
                have hev := hcomp x hx hS hD
                simpa [TernaryTree.eval_node, hxw] using hev)
              rw [hcardD'] at h
              omega
            · have hD'full : D'.card = 2 ^ n := by omega
              let dVal' := Function.update dVal w .false
              have hDlt' : D'.card < 2 ^ n → ∀ u ∈ D', dVal' u = .true := fun h => by omega
              have hDeq' : D'.card = 2 ^ n →
                  ∃ w₀, dVal' w₀ = .false ∧ ∀ u, u ≠ w₀ → dVal' u = .true := by
                intro _
                refine ⟨w, Function.update_self _ _ _, fun u hu => ?_⟩
                have hD'univ : D' = Finset.univ := Finset.eq_univ_of_card D' (by
                  simpa [BitString] using hD'full)
                have huD' : u ∈ D' := hD'univ ▸ Finset.mem_univ u
                have huD : u ∈ D := by
                  rcases Finset.mem_insert.mp huD' with rfl | h
                  · exact absurd rfl hu
                  · exact h
                dsimp only [dVal']
                rw [Function.update_of_ne hu]
                exact hallT u huD
              have h := ih₀ S D' a dVal' hSu hSv hDlt' hDeq' (fun x hx hS hD' => by
                have hxw : x (Sum.inr w) = .false := by
                  simpa [dVal'] using hD' w (Finset.mem_insert_self w D)
                have hD : ∀ u ∈ D, x (Sum.inr u) = dVal u := fun u hu => by
                  have hne : u ≠ w := fun h => hwD (h ▸ hu)
                  have hu' := hD' u (Finset.mem_insert_of_mem hu)
                  dsimp only [dVal'] at hu'
                  rwa [Function.update_of_ne hne] at hu'
                have hev := hcomp x hx hS hD
                simpa [TernaryTree.eval_node, hxw] using hev)
              rw [hcardD'] at h
              omega
    have h0 := hadv t ∅ ∅ (fun _ => .false) (fun _ => .true)
      (by simp) (by simp) (by simp)
      (fun h => absurd h (Nat.ne_of_lt (Nat.two_pow_pos n)))
      (fun x hx _ _ => ht x hx)
    simpa using h0

/-- Exact deterministic u-query complexity `D_u(MUX_n) = 2^n + n`. -/
theorem complexityU_muxFun (n : ℕ) : complexityU (muxFun n) = 2 ^ n + n := by
  have hk : Fintype.card (MuxIdx n) ≤ n + 2 ^ n := by rw [card_muxIdx]
  rw [← complexityUOn_eq_complexityU_of_card_le hk, theorem_29_muxFun_limited]
  have hle : n ≤ n + 2 ^ n := Nat.le_add_right n (2 ^ n)
  have hpow : 2 ^ n ≤ 2 ^ (n + 2 ^ n) := Nat.pow_le_pow_right (by decide) hle
  exact min_eq_right (Nat.add_le_add_right hpow n)

end

end Papers.lipics_mfcs_2025_17
