module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Auvray, Julien David, Richard
   Groult, Thierry Lecroq, "Cartesian Forest Matching", arXiv:2506.02704,
   https://arxiv.org/abs/2506.02704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02704.Defs

/-!
# Faithfulness of Left-to-Right and Right-to-Left Parent-Distance (`arXiv:2506.02704`, §3–4)

Proves `parentDistance_eq_iff` (`PD_x = PD_y ↔ F(x) = F(y)`) and `parentDistanceRL_eq_iff`
(`PD_RL(x) = PD_RL(y) ↔ F(x) = F(y)`) for *Cartesian Forest Matching* (`arXiv:2506.02704`,
`main.tex:303-341`, `474-475`).
-/

public section

namespace Papers.arxiv_2506_02704

/-! ### Faithfulness of the Parent-Distance Representation (`def:pd`) -/

/-- `parentDistanceAt x h = 0` iff `x[h]` is strictly smaller than every earlier element. -/
theorem parentDistanceAt_eq_zero_iff {α : Type*} [LinearOrder α] (x : List α)
    (h : Fin x.length) :
    parentDistanceAt x h = 0 ↔ ∀ j : Fin x.length, j < h → x[h] < x[j] := by
  rw [parentDistanceAt_eq]
  have hsm := smallIdx_le x h
  have heq := equalIdx_le x h
  split_ifs with h1 h2
  · constructor
    · intro hz; omega
    · intro hall
      have hsm0 : smallIdx x h = 0 :=
        Nat.eq_zero_of_le_zero ((smallIdx_le_iff x h 0).mpr fun j hj hlt =>
          absurd hlt (not_lt.mpr (le_of_lt (hall j hj))))
      omega
  · constructor
    · intro hz; omega
    · intro hall
      have heq0 : equalIdx x h = 0 :=
        Nat.eq_zero_of_le_zero ((equalIdx_le_iff x h 0).mpr fun j hj hveq =>
          absurd hveq (ne_of_gt (hall j hj)))
      omega
  · have hboth : smallIdx x h = 0 ∧ equalIdx x h = 0 :=
      (smallIdx_eq_equalIdx_iff x h).mp (by omega)
    simp only [true_iff]
    intro j hj
    have h1' : ¬(x[j] < x[h]) := fun hlt => by
      have := le_smallIdx hj hlt; omega
    have h2' : x[j] ≠ x[h] := fun heqv => by
      have := le_equalIdx hj heqv; omega
    exact lt_of_le_of_ne (not_lt.mp h1') (Ne.symm h2')

/-- `parentDistanceAt x h` equals `-(h - p)` iff `p < h`, `x[p] = x[h]`, and every element
strictly between `p` and `h` is strictly greater than `x[h]`. -/
theorem parentDistanceAt_eq_neg_iff {α : Type*} [LinearOrder α] (x : List α)
    (h : Fin x.length) (p : Fin x.length) (hp : p < h) :
    parentDistanceAt x h = -(((h.val - p.val : ℕ) : ℤ)) ↔
      x[p] = x[h] ∧ ∀ j : Fin x.length, p < j → j < h → x[h] < x[j] := by
  rw [parentDistanceAt_eq]
  have hsm := smallIdx_le x h
  have heq := equalIdx_le x h
  constructor
  · intro hpd
    split_ifs at hpd with h1 h2
    · omega
    · have heq_val : equalIdx x h = p.val + 1 := by omega
      obtain ⟨_, _, hpx, hnoeq⟩ := spec_of_equalIdx_eq_succ heq_val
      refine ⟨hpx, fun j hpj jh => ?_⟩
      have hne : x[j] ≠ x[h] := hnoeq j hpj jh
      have hnotlt : ¬(x[j] < x[h]) := fun hlt => by
        have := le_smallIdx jh hlt
        omega
      exact lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hne)
    · omega
  · rintro ⟨hpx, hmid⟩
    have heq_val : equalIdx x h = p.val + 1 := by
      refine le_antisymm ?_ (le_equalIdx hp hpx)
      rw [equalIdx_le_iff]
      intro j jh hjx
      by_contra hgt
      have hpj : p < j := by change p.val < j.val; omega
      exact ne_of_gt (hmid j hpj jh) hjx
    have hsm_lt : smallIdx x h < p.val + 1 := by
      by_contra hge
      cases hs : smallIdx x h with
      | zero => omega
      | succ k =>
        obtain ⟨hk', hkh, hkx, _⟩ := spec_of_smallIdx_eq_succ hs
        by_cases hkp : k = p.val
        · subst hkp; exact ne_of_lt hkx hpx
        · have hpj : p < (⟨k, hk'⟩ : Fin x.length) := by
            change p.val < k; omega
          exact not_lt.mpr (le_of_lt (hmid ⟨k, hk'⟩ hpj hkh)) hkx
    split_ifs with h1 h2
    · omega
    · omega
    · omega

/-- `parentDistanceAt` on a prefix `l` of `l ++ r` agrees with `parentDistanceAt` on `l ++ r`. -/
theorem parentDistanceAt_append_left {α : Type*} [LinearOrder α] (l r : List α)
    (i : Fin l.length) :
    parentDistanceAt (l ++ r) ⟨i.val, by simp; omega⟩ = parentDistanceAt l i := by
  have hsm : smallIdx (l ++ r) ⟨i.val, by simp; omega⟩ = smallIdx l i := by
    refine le_antisymm ?_ ?_
    · rw [smallIdx_le_iff]
      intro j hj hlt
      have hjl : j.val < l.length := by change j.val < i.val at hj; omega
      have hlt' : l[j.val] < l[i.val] := by
        simpa [List.getElem_append_left hjl, List.getElem_append_left i.isLt] using hlt
      exact le_smallIdx (x := l) (h := i) (j := ⟨j.val, hjl⟩) hj hlt'
    · rw [smallIdx_le_iff]
      intro j hj hlt
      have hlt' : (l ++ r)[j.val]'(by simp; omega) < (l ++ r)[i.val]'(by simp; omega) := by
        simpa [List.getElem_append_left j.isLt, List.getElem_append_left i.isLt] using hlt
      exact le_smallIdx (x := l ++ r) (h := ⟨i.val, by simp; omega⟩)
        (j := ⟨j.val, by simp; omega⟩) hj hlt'
  have heq : equalIdx (l ++ r) ⟨i.val, by simp; omega⟩ = equalIdx l i := by
    refine le_antisymm ?_ ?_
    · rw [equalIdx_le_iff]
      intro j hj hveq
      have hjl : j.val < l.length := by change j.val < i.val at hj; omega
      have hveq' : l[j.val] = l[i.val] := by
        simpa [List.getElem_append_left hjl, List.getElem_append_left i.isLt] using hveq
      exact le_equalIdx (x := l) (h := i) (j := ⟨j.val, hjl⟩) hj hveq'
    · rw [equalIdx_le_iff]
      intro j hj hveq
      have hveq' : (l ++ r)[j.val]'(by simp; omega) = (l ++ r)[i.val]'(by simp; omega) := by
        simpa [List.getElem_append_left j.isLt, List.getElem_append_left i.isLt] using hveq
      exact le_equalIdx (x := l ++ r) (h := ⟨i.val, by simp; omega⟩)
        (j := ⟨j.val, by simp; omega⟩) hj hveq'
  rw [parentDistanceAt_eq, parentDistanceAt_eq, hsm, heq]

/-- Helper: indexing into `u ++ m :: (b ++ v)` inside `b`. -/
private theorem getElem_u_m_b_v {α : Type*} (u b v : List α) (m : α) (k : ℕ) (hk : k < b.length) :
    (u ++ m :: (b ++ v))[u.length + 1 + k]'(by simp; omega) = b[k] := by
  rw [List.getElem_append_right (by omega)]
  have hsub : u.length + 1 + k - u.length = k + 1 := by omega
  simp only [hsub, List.getElem_cons_succ, List.getElem_append_left hk]

/-- Helper: congruence of `List.getElem` across list equality. -/
private theorem getElem_congr_list {γ : Type*} {w₁ w₂ : List γ} (h : w₁ = w₂) (i : ℕ)
    (h₁ : i < w₁.length) (h₂ : i < w₂.length) : w₁[i]'h₁ = w₂[i]'h₂ := by
  subst h; rfl

/-- Helper: congruence of `parentDistanceAt` across list equality. -/
private theorem parentDistanceAt_congr_list {α : Type*} [LinearOrder α] {x₁ x₂ : List α}
    (h : x₁ = x₂) (i : ℕ) (h₁ : i < x₁.length) (h₂ : i < x₂.length) :
    parentDistanceAt x₁ ⟨i, h₁⟩ = parentDistanceAt x₂ ⟨i, h₂⟩ := by
  subst h; rfl

/-- Helper: congruence of `parentDistanceAt` across equal index values. -/
private theorem parentDistanceAt_congr_idx {α : Type*} [LinearOrder α] {x : List α}
    {i j : ℕ} (hij : i = j) (hi : i < x.length) (hj : j < x.length) :
    parentDistanceAt x ⟨i, hi⟩ = parentDistanceAt x ⟨j, hj⟩ := by
  subst hij; rfl

/-- Helper: indexing into `u ++ m :: (b ++ v)` at index `t` with
`u.length < t < u.length + 1 + b.length`. -/
private theorem getElem_u_m_b_v_of_gt {α : Type*} (u b v : List α) (m : α)
    (t : ℕ) (ht1 : u.length < t) (ht2 : t < u.length + 1 + b.length) :
    (u ++ m :: (b ++ v))[t]'(by simp; omega) = b[t - (u.length + 1)]'(by omega) := by
  rw [← getElem_u_m_b_v u b v m (t - (u.length + 1)) (by omega)]
  congr 1; omega

/-- Helper: `parentDistanceAt` on a right sub-block `b` strictly preceded by a minimum `x[p] = m`
where every element of `b` is strictly greater than `m`. -/
private theorem parentDistanceAt_right_block {α : Type*} [LinearOrder α]
    (u b v : List α) (m : α) (hb : ∀ a ∈ b, m < a) (i : Fin b.length) :
    let x := u ++ m :: (b ++ v)
    let h : Fin x.length := ⟨u.length + 1 + i.val, by simp [x]; omega⟩
    parentDistanceAt x h =
      if parentDistanceAt b i = 0 then ((i.val + 1 : ℕ) : ℤ) else parentDistanceAt b i := by
  intro x h
  have hxm : x[u.length]'(by simp [x]) = m := by simp [x]
  have hxh : x[h.val] = b[i.val] := getElem_u_m_b_v u b v m i.val i.isLt
  have hmb : m < b[i.val] := hb b[i.val] (List.getElem_mem i.isLt)
  have hsm_ge : u.length + 1 ≤ smallIdx x h := by
    refine le_smallIdx (x := x) (h := h) (j := ⟨u.length, by simp [x]⟩)
      (by change u.length < u.length + 1 + i.val; omega) ?_
    change x[u.length]'(by simp [x]) < x[h.val]
    rw [hxm, hxh]; exact hmb
  have hsm_block : ∀ k : Fin b.length, k < i → b[k] < b[i] →
      u.length + 1 + (k.val + 1) ≤ smallIdx x h := by
    intro k hk hlt
    refine le_smallIdx (x := x) (h := h) (j := ⟨u.length + 1 + k.val, by simp [x]; omega⟩)
      (by change u.length + 1 + k.val < u.length + 1 + i.val; omega) ?_
    change x[u.length + 1 + k.val]'(by simp [x]; omega) < x[h.val]
    rw [getElem_u_m_b_v u b v m k.val k.isLt, hxh]; exact hlt
  have heq_block : ∀ k : Fin b.length, k < i → b[k] = b[i] →
      u.length + 1 + (k.val + 1) ≤ equalIdx x h := by
    intro k hk hveq
    refine le_equalIdx (x := x) (h := h) (j := ⟨u.length + 1 + k.val, by simp [x]; omega⟩)
      (by change u.length + 1 + k.val < u.length + 1 + i.val; omega) ?_
    change x[u.length + 1 + k.val]'(by simp [x]; omega) = x[h.val]
    rw [getElem_u_m_b_v u b v m k.val k.isLt, hxh]; exact hveq
  by_cases h0 : parentDistanceAt b i = 0
  · simp only [h0, ↓reduceIte]
    have hall := (parentDistanceAt_eq_zero_iff b i).mp h0
    have hsm_eq : smallIdx x h = u.length + 1 := by
      refine le_antisymm ?_ hsm_ge
      rw [smallIdx_le_iff]
      intro j hj hlt
      by_contra hgt
      have hj1 : u.length < j.val := by omega
      have hj2 : j.val < u.length + 1 + i.val := hj
      have hjl : j.val - (u.length + 1) < b.length := by omega
      let k : Fin b.length := ⟨j.val - (u.length + 1), hjl⟩
      have hki : k < i := by change j.val - (u.length + 1) < i.val; omega
      have hxj : x[j.val] = b[k.val] := getElem_u_m_b_v_of_gt u b v m j.val hj1 (by omega)
      change x[j.val] < x[h.val] at hlt
      rw [hxj, hxh] at hlt
      exact not_lt.mpr (le_of_lt (hall k hki)) hlt
    have heq_lt : equalIdx x h < u.length + 1 := by
      by_contra hge
      cases he : equalIdx x h with
      | zero => omega
      | succ t =>
        obtain ⟨ht', hth, htx, _⟩ := spec_of_equalIdx_eq_succ he
        have hth' : t < u.length + 1 + i.val := hth
        by_cases htu : t = u.length
        · subst htu; change x[u.length] = x[h.val] at htx; rw [hxm, hxh] at htx
          exact ne_of_lt hmb htx
        · have ht1 : u.length < t := by omega
          have htl : t - (u.length + 1) < b.length := by omega
          let k : Fin b.length := ⟨t - (u.length + 1), htl⟩
          have hki : k < i := by change t - (u.length + 1) < i.val; omega
          have hxt : x[t] = b[k.val] := getElem_u_m_b_v_of_gt u b v m t ht1 (by omega)
          change x[t] = x[h.val] at htx
          rw [hxt, hxh] at htx
          exact ne_of_gt (hall k hki) htx
    rw [parentDistanceAt_eq]
    have hgt : smallIdx x h > equalIdx x h := by omega
    simp only [hgt, ↓reduceIte]
    change ((u.length + 1 + i.val + 1 : ℕ) : ℤ) - (smallIdx x h : ℤ) = ((i.val + 1 : ℕ) : ℤ)
    rw [hsm_eq]; omega
  · simp only [h0, ↓reduceIte]
    have hsm_eq : smallIdx x h =
        if smallIdx b i = 0 then u.length + 1 else u.length + 1 + smallIdx b i := by
      split_ifs with hs0
      · refine le_antisymm ?_ hsm_ge
        rw [smallIdx_le_iff]
        intro j hj hlt
        by_contra hgt
        have hj1 : u.length < j.val := by omega
        have hj2 : j.val < u.length + 1 + i.val := hj
        have hjl : j.val - (u.length + 1) < b.length := by omega
        let k : Fin b.length := ⟨j.val - (u.length + 1), hjl⟩
        have hki : k < i := by change j.val - (u.length + 1) < i.val; omega
        have hxj : x[j.val] = b[k.val] := getElem_u_m_b_v_of_gt u b v m j.val hj1 (by omega)
        change x[j.val] < x[h.val] at hlt
        rw [hxj, hxh] at hlt
        have := le_smallIdx hki hlt; omega
      · cases hs : smallIdx b i with
        | zero => exact absurd hs hs0
        | succ t =>
          obtain ⟨ht', hti, htb, _⟩ := spec_of_smallIdx_eq_succ hs
          refine le_antisymm ?_ (by simpa [Nat.add_assoc] using hsm_block ⟨t, ht'⟩ hti htb)
          rw [smallIdx_le_iff]
          intro j hj hlt
          by_cases hju : j.val < u.length + 1
          · omega
          · have hj1 : u.length < j.val := by omega
            have hj2 : j.val < u.length + 1 + i.val := hj
            have hjl : j.val - (u.length + 1) < b.length := by omega
            let k : Fin b.length := ⟨j.val - (u.length + 1), hjl⟩
            have hki : k < i := by change j.val - (u.length + 1) < i.val; omega
            have hxj : x[j.val] = b[k.val] := getElem_u_m_b_v_of_gt u b v m j.val hj1 (by omega)
            change x[j.val] < x[h.val] at hlt
            rw [hxj, hxh] at hlt
            have hle := le_smallIdx hki hlt
            rw [hs] at hle
            have hkval : k.val = j.val - (u.length + 1) := rfl
            omega
    have heq_cases :
        (equalIdx b i = 0 → equalIdx x h < u.length + 1) ∧
        (equalIdx b i ≠ 0 → equalIdx x h = u.length + 1 + equalIdx b i) := by
      refine ⟨?_, ?_⟩
      · intro he0
        by_contra hge
        cases he : equalIdx x h with
        | zero => omega
        | succ t =>
          obtain ⟨ht', hth, htx, _⟩ := spec_of_equalIdx_eq_succ he
          have hth' : t < u.length + 1 + i.val := hth
          by_cases htu : t = u.length
          · subst htu; change x[u.length] = x[h.val] at htx; rw [hxm, hxh] at htx
            exact ne_of_lt hmb htx
          · have ht1 : u.length < t := by omega
            have htl : t - (u.length + 1) < b.length := by omega
            let k : Fin b.length := ⟨t - (u.length + 1), htl⟩
            have hki : k < i := by change t - (u.length + 1) < i.val; omega
            have hxt : x[t] = b[k.val] := getElem_u_m_b_v_of_gt u b v m t ht1 (by omega)
            change x[t] = x[h.val] at htx
            rw [hxt, hxh] at htx
            have := le_equalIdx hki htx; omega
      · intro he0
        cases he : equalIdx b i with
        | zero => exact absurd he he0
        | succ t =>
          obtain ⟨ht', hti, htb, _⟩ := spec_of_equalIdx_eq_succ he
          refine le_antisymm ?_ (by simpa [Nat.add_assoc] using heq_block ⟨t, ht'⟩ hti htb)
          rw [equalIdx_le_iff]
          intro j hj hveq
          by_cases hju : j.val < u.length + 1
          · omega
          · have hj1 : u.length < j.val := by omega
            have hj2 : j.val < u.length + 1 + i.val := hj
            have hjl : j.val - (u.length + 1) < b.length := by omega
            let k : Fin b.length := ⟨j.val - (u.length + 1), hjl⟩
            have hki : k < i := by change j.val - (u.length + 1) < i.val; omega
            have hxj : x[j.val] = b[k.val] := getElem_u_m_b_v_of_gt u b v m j.val hj1 (by omega)
            change x[j.val] = x[h.val] at hveq
            rw [hxj, hxh] at hveq
            have hle := le_equalIdx hki hveq
            rw [he] at hle
            have hkval : k.val = j.val - (u.length + 1) := rfl
            omega
    have hnotboth : ¬(smallIdx b i = 0 ∧ equalIdx b i = 0) := by
      intro ⟨h1, h2⟩
      apply h0
      rw [parentDistanceAt_eq, h1, h2]
      simp
    rw [parentDistanceAt_eq, parentDistanceAt_eq]
    by_cases hsb0 : smallIdx b i = 0
    · have heb0 : equalIdx b i ≠ 0 := fun h' => hnotboth ⟨hsb0, h'⟩
      have hsmx : smallIdx x h = u.length + 1 := by simpa [hsb0] using hsm_eq
      have heqx : equalIdx x h = u.length + 1 + equalIdx b i := heq_cases.2 heb0
      have hlt1 : ¬(smallIdx x h > equalIdx x h) := by omega
      have hlt2 : smallIdx x h < equalIdx x h := by omega
      have hlt3 : ¬(smallIdx b i > equalIdx b i) := by omega
      have hlt4 : smallIdx b i < equalIdx b i := by omega
      simp only [hlt1, hlt2, hlt3, hlt4, ↓reduceIte]
      change -(((u.length + 1 + i.val + 1 : ℕ) : ℤ) - (equalIdx x h : ℤ)) =
        -(((i.val + 1 : ℕ) : ℤ) - (equalIdx b i : ℤ))
      rw [heqx]; omega
    · have hsmx : smallIdx x h = u.length + 1 + smallIdx b i := by simpa [hsb0] using hsm_eq
      by_cases heb0 : equalIdx b i = 0
      · have heqx_lt : equalIdx x h < u.length + 1 := heq_cases.1 heb0
        have hgt1 : smallIdx x h > equalIdx x h := by omega
        have hgt2 : smallIdx b i > equalIdx b i := by omega
        simp only [hgt1, hgt2, ↓reduceIte]
        change ((u.length + 1 + i.val + 1 : ℕ) : ℤ) - (smallIdx x h : ℤ) =
          ((i.val + 1 : ℕ) : ℤ) - (smallIdx b i : ℤ)
        rw [hsmx]; omega
      · have heqx : equalIdx x h = u.length + 1 + equalIdx b i := heq_cases.2 heb0
        have hne_se : smallIdx b i ≠ equalIdx b i := fun heq_se =>
          hnotboth ((smallIdx_eq_equalIdx_iff b i).mp heq_se)
        by_cases hgt : smallIdx b i > equalIdx b i
        · have hgt1 : smallIdx x h > equalIdx x h := by omega
          simp only [hgt1, hgt, ↓reduceIte]
          change ((u.length + 1 + i.val + 1 : ℕ) : ℤ) - (smallIdx x h : ℤ) =
            ((i.val + 1 : ℕ) : ℤ) - (smallIdx b i : ℤ)
          rw [hsmx]; omega
        · have hlt : smallIdx b i < equalIdx b i := by omega
          have hgt1 : ¬(smallIdx x h > equalIdx x h) := by omega
          have hlt1 : smallIdx x h < equalIdx x h := by omega
          simp only [hgt1, hlt1, hgt, hlt, ↓reduceIte]
          change -(((u.length + 1 + i.val + 1 : ℕ) : ℤ) - (equalIdx x h : ℤ)) =
            -(((i.val + 1 : ℕ) : ℤ) - (equalIdx b i : ℤ))
          rw [heqx]; omega

/-- A nonempty right block entry `parentDistanceAt b i` is never equal to `i + 1`. -/
private theorem parentDistanceAt_ne_succ {α : Type*} [LinearOrder α] (b : List α)
    (i : Fin b.length) : parentDistanceAt b i ≠ ((i.val + 1 : ℕ) : ℤ) := by
  rw [parentDistanceAt_eq]
  have hsm := smallIdx_le b i
  have heq := equalIdx_le b i
  split_ifs with h1 h2
  · omega
  · omega
  · omega

/-- Helper: decomposing `x = u ++ m :: (b ++ v)` at a minimum `m` allows `parentDistance b`
to be recovered from `parentDistance x` and conversely. -/
private theorem parentDistance_right_block_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (u₁ b₁ v₁ : List α) (m₁ : α) (hb₁ : ∀ a ∈ b₁, m₁ < a)
    (u₂ b₂ v₂ : List β) (m₂ : β) (hb₂ : ∀ a ∈ b₂, m₂ < a)
    (hb : b₁.length = b₂.length) :
    (∀ (i : ℕ) (hi₁ : i < b₁.length),
      parentDistanceAt (u₁ ++ m₁ :: (b₁ ++ v₁)) ⟨u₁.length + 1 + i, by simp; omega⟩ =
      parentDistanceAt (u₂ ++ m₂ :: (b₂ ++ v₂)) ⟨u₂.length + 1 + i, by simp; omega⟩) ↔
    parentDistance b₁ = parentDistance b₂ := by
  constructor
  · intro hall
    refine List.ext_getElem (by simp [hb]) ?_
    intro i hi1 hi2
    have hi : i < b₁.length := by simpa using hi1
    have h1 := parentDistanceAt_right_block u₁ b₁ v₁ m₁ hb₁ ⟨i, hi⟩
    have h2 := parentDistanceAt_right_block u₂ b₂ v₂ m₂ hb₂ ⟨i, hb ▸ hi⟩
    have heq := hall i hi
    rw [h1, h2] at heq
    have hne1 := parentDistanceAt_ne_succ b₁ ⟨i, hi⟩
    have hne2 := parentDistanceAt_ne_succ b₂ ⟨i, hb ▸ hi⟩
    rw [parentDistance_getElem, parentDistance_getElem]
    split_ifs at heq with hz1 hz2 hz2
    · rw [hz1, hz2]
    · exact absurd heq.symm hne2
    · exact absurd heq hne1
    · exact heq
  · intro hpd i hi
    have h1 := parentDistanceAt_right_block u₁ b₁ v₁ m₁ hb₁ ⟨i, hi⟩
    have h2 := parentDistanceAt_right_block u₂ b₂ v₂ m₂ hb₂ ⟨i, hb ▸ hi⟩
    have hget : parentDistanceAt b₁ ⟨i, hi⟩ = parentDistanceAt b₂ ⟨i, hb ▸ hi⟩ := by
      have h := congrArg (fun l : List ℤ => l[i]?) hpd
      have hi1 : i < (parentDistance b₁).length := by simpa using hi
      have hi2 : i < (parentDistance b₂).length := by simpa [hb] using hi
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        parentDistance_getElem, parentDistance_getElem] at h
      exact Option.some.inj h
    rw [h1, h2, hget]

/-- Helper: decomposing `x = l ++ bs.flatMap (m :: ·)` into blocks of `splitAtVal`. -/
private theorem splitAtVal_decomp {α : Type*} [LinearOrder α] {x : List α} (hx : x ≠ []) :
    ∃ (l : List α) (bs : List (List α)),
      splitAtVal (listMin x hx) x = l :: bs ∧
      1 ≤ bs.length ∧
      x = l ++ bs.flatMap (fun b => listMin x hx :: b) ∧
      (∀ a ∈ l, listMin x hx < a) ∧
      (∀ b ∈ bs, ∀ a ∈ b, listMin x hx < a) := by
  set m := listMin x hx
  have hm : m ∈ x := listMin_mem x hx
  have hlen2 : 2 ≤ (splitAtVal m x).length := two_le_length_splitAtVal hm
  cases hsp : splitAtVal m x with
  | nil => rw [hsp] at hlen2; simp at hlen2
  | cons l bs =>
    have hbs : 1 ≤ bs.length := by rw [hsp] at hlen2; simp at hlen2; omega
    have hx_eq : x = l ++ bs.flatMap (fun b => m :: b) := by
      have hint := intercalate_splitAtVal m x
      rw [hsp] at hint
      rw [← hint]
      clear * -
      induction bs generalizing l with
      | nil => simp [List.intercalate]
      | cons b bs ih =>
        have h2 : List.intercalate [m] (l :: b :: bs) =
            l ++ m :: List.intercalate [m] (b :: bs) := by
          simp [List.intercalate, List.intersperse]
        rw [h2, ih b]
        simp
    have hl : ∀ a ∈ l, m < a := fun a ha => by
      have ⟨hmem, hne⟩ := mem_of_mem_splitAtVal (hsp ▸ List.mem_cons_self) ha
      exact lt_of_le_of_ne (listMin_le x hx hmem) (Ne.symm hne)
    have hbs_gt : ∀ b ∈ bs, ∀ a ∈ b, m < a := fun b hb a ha => by
      have ⟨hmem, hne⟩ := mem_of_mem_splitAtVal (hsp ▸ List.mem_cons_of_mem l hb) ha
      exact lt_of_le_of_ne (listMin_le x hx hmem) (Ne.symm hne)
    exact ⟨l, bs, rfl, hbs, hx_eq, hl, hbs_gt⟩

/-- Helper: at position `i > u.length` inside `u ++ m :: (b ++ rs.flatMap (m :: ·))`,
`PD[i] = -(i - u.length)` iff `rs` is nonempty and `i` is the exact start of the next root. -/
private theorem pd_eq_neg_next_min_iff {γ : Type*} [LinearOrder γ]
    (u b : List γ) (rs : List (List γ)) (m : γ) (hbg : ∀ a ∈ b, m < a)
    (i : ℕ) (hi1 : u.length < i)
    (hi2 : i < (u ++ m :: (b ++ rs.flatMap (fun c => m :: c))).length) :
    let x := u ++ m :: (b ++ rs.flatMap (fun c => m :: c))
    parentDistanceAt x ⟨i, hi2⟩ = -(((i - u.length : ℕ) : ℤ)) ↔
      rs ≠ [] ∧ i = u.length + 1 + b.length := by
  intro x
  rw [parentDistanceAt_eq_neg_iff x ⟨i, hi2⟩ ⟨u.length, by simp [x]⟩ hi1]
  have hxu : x[u.length]'(by simp [x]) = m := by simp [x]
  change (x[u.length]'(by simp [x]) = x[i]'hi2 ∧ _) ↔ _
  rw [hxu]
  constructor
  · rintro ⟨hxi, hmid⟩
    by_cases hlt : i < u.length + 1 + b.length
    · have hk : i - (u.length + 1) < b.length := by omega
      have hval : x[i]'hi2 = b[i - (u.length + 1)]'hk :=
        getElem_u_m_b_v_of_gt u b (rs.flatMap (fun c => m :: c)) m i hi1 hlt
      exact absurd hxi (ne_of_lt (hval ▸ hbg _ (List.getElem_mem hk)))
    · by_cases heq : i = u.length + 1 + b.length
      · refine ⟨?_, heq⟩
        intro hrs; subst hrs
        simp at hi2; omega
      · have hrs : rs ≠ [] := by
          intro h; subst h; simp at hi2; omega
        rcases List.exists_cons_of_ne_nil hrs with ⟨c, cs, rfl⟩
        have hjlt : u.length + 1 + b.length < x.length := by simp [x]; omega
        have hjval : x[u.length + 1 + b.length]'hjlt = m := by
          simp only [x, List.flatMap_cons]
          rw [List.getElem_append_right (by omega)]
          have hsub : u.length + 1 + b.length - u.length = b.length + 1 := by omega
          simp [hsub]
        have hcontra := hmid ⟨u.length + 1 + b.length, hjlt⟩
          (by change u.length < u.length + 1 + b.length; omega)
          (by change u.length + 1 + b.length < i; omega)
        change x[i]'hi2 < x[u.length + 1 + b.length]'hjlt at hcontra
        rw [hjval] at hcontra
        exact absurd hxi (ne_of_gt hcontra)
  · rintro ⟨hrs, rfl⟩
    rcases List.exists_cons_of_ne_nil hrs with ⟨c, cs, rfl⟩
    have hxm_j : x[u.length + 1 + b.length]'hi2 = m := by
      simp only [x, List.flatMap_cons]
      rw [List.getElem_append_right (by omega)]
      have hsub : u.length + 1 + b.length - u.length = b.length + 1 := by omega
      simp [hsub]
    refine ⟨hxm_j.symm, fun j hju hji => ?_⟩
    have hju' : u.length < j.val := hju
    have hji' : j.val < u.length + 1 + b.length := hji
    have hk : j.val - (u.length + 1) < b.length := by omega
    have hval : x[j.val] = b[j.val - (u.length + 1)]'hk :=
      getElem_u_m_b_v_of_gt u b ((c :: cs).flatMap (fun d => m :: d)) m j.val hju' hji'
    change x[u.length + 1 + b.length]'hi2 < x[j.val]
    rw [hxm_j, hval]
    exact hbg _ (List.getElem_mem hk)

/-- Helper: sibling blocks `bs` have identical `cartesianForest` iff their `parentDistance`
segments match inside `u ++ bs.flatMap (m :: ·)`. -/
private theorem sibling_blocks_pd_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (m₁ : α) (m₂ : β) :
    ∀ (k : ℕ) (u₁ : List α) (bs₁ : List (List α)) (u₂ : List β) (bs₂ : List (List β)),
      (bs₁.flatMap (fun b => m₁ :: b)).length ≤ k →
      u₁.length = u₂.length →
      1 ≤ bs₁.length → 1 ≤ bs₂.length →
      (∀ a ∈ u₁, m₁ ≤ a) → (∀ a ∈ u₂, m₂ ≤ a) →
      (∀ b ∈ bs₁, ∀ a ∈ b, m₁ < a) → (∀ b ∈ bs₂, ∀ a ∈ b, m₂ < a) →
      (∀ (x : List α) (y : List β), x.length < k →
        (parentDistance x = parentDistance y ↔ cartesianForest x = cartesianForest y)) →
      let x₁ := u₁ ++ bs₁.flatMap (fun b => m₁ :: b)
      let x₂ := u₂ ++ bs₂.flatMap (fun b => m₂ :: b)
      (x₁.length = x₂.length ∧
        ∀ (i : ℕ), u₁.length < i → ∀ (hi₁ : i < x₁.length) (hi₂ : i < x₂.length),
          parentDistanceAt x₁ ⟨i, hi₁⟩ = parentDistanceAt x₂ ⟨i, hi₂⟩) ↔
      bs₁.map cartesianForest = bs₂.map cartesianForest := by
  intro k
  induction k with
  | zero =>
    intro u₁ bs₁ u₂ bs₂ hlen _ hbs₁ _ _ _ _ _ _
    cases bs₁ with
    | nil => simp at hbs₁
    | cons b bs => simp at hlen
  | succ k ih =>
    intro u₁ bs₁ u₂ bs₂ hlen hu hbs₁ hbs₂ hu₁ hu₂ hb₁ hb₂ hcf
    cases bs₁ with
    | nil => simp at hbs₁
    | cons b₁ rs₁ =>
      cases bs₂ with
      | nil => simp at hbs₂
      | cons b₂ rs₂ =>
        set tail₁ := rs₁.flatMap (fun b => m₁ :: b)
        set tail₂ := rs₂.flatMap (fun b => m₂ :: b)
        set x₁ := u₁ ++ m₁ :: (b₁ ++ tail₁)
        set x₂ := u₂ ++ m₂ :: (b₂ ++ tail₂)
        have hx₁_def : u₁ ++ (b₁ :: rs₁).flatMap (fun b => m₁ :: b) = x₁ := by
          simp [x₁, tail₁]
        have hx₂_def : u₂ ++ (b₂ :: rs₂).flatMap (fun b => m₂ :: b) = x₂ := by
          simp [x₂, tail₂]
        rw [hx₁_def, hx₂_def]
        have hb₁_gt : ∀ a ∈ b₁, m₁ < a := hb₁ b₁ List.mem_cons_self
        have hb₂_gt : ∀ a ∈ b₂, m₂ < a := hb₂ b₂ List.mem_cons_self
        have hlen_flat : (b₁.length + 1) + tail₁.length ≤ k + 1 := by
          have h1 : ((b₁ :: rs₁).flatMap (fun b => m₁ :: b)).length =
              (b₁.length + 1) + tail₁.length := by
            simp only [tail₁, List.flatMap_cons, List.length_append, List.length_cons]
          omega
        constructor
        · rintro ⟨hlen_eq, hpd_eq⟩
          have hrs_iff : (rs₁ ≠ [] ↔ rs₂ ≠ []) ∧ b₁.length = b₂.length := by
            by_cases h1 : rs₁ = []
            · subst h1
              have h2 : rs₂ = [] := by
                by_contra h2ne
                have hi2 : u₂.length + 1 + b₂.length < x₂.length := by
                  rcases List.exists_cons_of_ne_nil h2ne with ⟨c, cs, rfl⟩
                  simp [x₂, tail₂]; omega
                have hpd2 := (pd_eq_neg_next_min_iff u₂ b₂ rs₂ m₂ hb₂_gt
                  (u₂.length + 1 + b₂.length) (by omega) hi2).mpr ⟨h2ne, rfl⟩
                have hi1 : u₂.length + 1 + b₂.length < x₁.length := by omega
                have hpd1 : parentDistanceAt x₁ ⟨u₂.length + 1 + b₂.length, hi1⟩ =
                    -(((u₂.length + 1 + b₂.length - u₁.length : ℕ) : ℤ)) := by
                  rw [hpd_eq _ (by omega) hi1 hi2, hpd2, hu]
                have hcontra := (pd_eq_neg_next_min_iff u₁ b₁ [] m₁ hb₁_gt
                  (u₂.length + 1 + b₂.length) (by omega) hi1).mp hpd1
                exact hcontra.1 rfl
              subst h2
              refine ⟨by simp, ?_⟩
              simp only [x₁, x₂, tail₁, tail₂, List.flatMap_nil, List.append_nil,
                List.length_append, List.length_cons] at hlen_eq
              omega
            · have hi1 : u₁.length + 1 + b₁.length < x₁.length := by
                rcases List.exists_cons_of_ne_nil h1 with ⟨c, cs, rfl⟩
                simp [x₁, tail₁]; omega
              have hpd1 := (pd_eq_neg_next_min_iff u₁ b₁ rs₁ m₁ hb₁_gt
                (u₁.length + 1 + b₁.length) (by omega) hi1).mpr ⟨h1, rfl⟩
              have hi2 : u₁.length + 1 + b₁.length < x₂.length := by omega
              have hpd2 : parentDistanceAt x₂ ⟨u₁.length + 1 + b₁.length, hi2⟩ =
                  -(((u₁.length + 1 + b₁.length - u₂.length : ℕ) : ℤ)) := by
                rw [← hpd_eq _ (by omega) hi1 hi2, hpd1, hu]
              have h2 := (pd_eq_neg_next_min_iff u₂ b₂ rs₂ m₂ hb₂_gt
                (u₁.length + 1 + b₁.length) (by omega) hi2).mp hpd2
              exact ⟨by simp [h1, h2.1], by omega⟩
          have hb_len : b₁.length = b₂.length := hrs_iff.2
          have hb_pd : parentDistance b₁ = parentDistance b₂ :=
            (parentDistance_right_block_iff u₁ b₁ tail₁ m₁ hb₁_gt
              u₂ b₂ tail₂ m₂ hb₂_gt hb_len).mp (fun i hi => by
                have hi1 : u₁.length + 1 + i < x₁.length := by simp [x₁]; omega
                have hi2 : u₂.length + 1 + i < x₂.length := by simp [x₂]; omega
                have h := hpd_eq (u₁.length + 1 + i) (by omega) hi1 (by omega)
                simpa [hu] using h)
          have hb_cf : cartesianForest b₁ = cartesianForest b₂ :=
            (hcf b₁ b₂ (by omega)).mp hb_pd
          simp only [List.map_cons, List.cons.injEq]
          refine ⟨hb_cf, ?_⟩
          by_cases h1 : rs₁ = []
          · subst h1
            have h2 : rs₂ = [] := by
              by_contra hne; exact (hrs_iff.1.mpr hne) rfl
            subst h2; rfl
          · have h2 : rs₂ ≠ [] := hrs_iff.1.mp h1
            have hlen_u' : (u₁ ++ m₁ :: b₁).length = (u₂ ++ m₂ :: b₂).length := by
              simp [hu, hb_len]
            have hx1_rew : (u₁ ++ m₁ :: b₁) ++ tail₁ = x₁ := by simp [x₁, List.append_assoc]
            have hx2_rew : (u₂ ++ m₂ :: b₂) ++ tail₂ = x₂ := by simp [x₂, List.append_assoc]
            have htail_le' : (rs₁.flatMap (fun b => m₁ :: b)).length ≤ k := by
              change tail₁.length ≤ k; omega
            refine (ih (u₁ ++ m₁ :: b₁) rs₁ (u₂ ++ m₂ :: b₂) rs₂ htail_le' hlen_u'
              (List.length_pos_of_ne_nil h1) (List.length_pos_of_ne_nil h2)
              (fun a ha => by
                simp only [List.mem_append, List.mem_cons] at ha
                rcases ha with ha | rfl | ha
                · exact hu₁ a ha
                · exact le_rfl
                · exact le_of_lt (hb₁_gt a ha))
              (fun a ha => by
                simp only [List.mem_append, List.mem_cons] at ha
                rcases ha with ha | rfl | ha
                · exact hu₂ a ha
                · exact le_rfl
                · exact le_of_lt (hb₂_gt a ha))
              (fun b hb => hb₁ b (List.mem_cons_of_mem b₁ hb))
              (fun b hb => hb₂ b (List.mem_cons_of_mem b₂ hb))
              (fun x y hlt => hcf x y (by omega))).mp ?_
            rw [hx1_rew, hx2_rew]
            refine ⟨hlen_eq, fun i hi hi₁ hi₂ => ?_⟩
            simp only [List.length_append, List.length_cons] at hi
            exact hpd_eq i (by omega) hi₁ hi₂
        · intro hmap
          simp only [List.map_cons, List.cons.injEq] at hmap
          rcases hmap with ⟨hb_cf, hrs_cf⟩
          have hb_len : b₁.length = b₂.length := by
            have h1 := cartesianForest_numNodes b₁
            have h2 := cartesianForest_numNodes b₂
            rw [hb_cf] at h1; omega
          have hb_pd : parentDistance b₁ = parentDistance b₂ :=
            (hcf b₁ b₂ (by omega)).mpr hb_cf
          have hb_seg := (parentDistance_right_block_iff u₁ b₁ tail₁ m₁ hb₁_gt
            u₂ b₂ tail₂ m₂ hb₂_gt hb_len).mpr hb_pd
          by_cases h1 : rs₁ = []
          · subst h1
            have h2 : rs₂ = [] := by
              cases rs₂ with
              | nil => rfl
              | cons _ _ => simp at hrs_cf
            subst h2
            refine ⟨by simp [x₁, x₂, tail₁, tail₂, hu, hb_len], fun i hi hi₁ hi₂ => ?_⟩
            have hi_b : i - (u₁.length + 1) < b₁.length := by
              simp [x₁, tail₁] at hi₁; omega
            have hseg := hb_seg (i - (u₁.length + 1)) hi_b
            have hidx1 : u₁.length + 1 + (i - (u₁.length + 1)) = i := by omega
            have hidx2 : u₂.length + 1 + (i - (u₁.length + 1)) = i := by omega
            rw [parentDistanceAt_congr_idx hidx1.symm hi₁ _,
              parentDistanceAt_congr_idx hidx2.symm hi₂ _]
            exact hseg
          · have h2 : rs₂ ≠ [] := by
              intro h; subst h; simp [h1] at hrs_cf
            have hlen_u' : (u₁ ++ m₁ :: b₁).length = (u₂ ++ m₂ :: b₂).length := by
              simp [hu, hb_len]
            have hx1_rew : (u₁ ++ m₁ :: b₁) ++ tail₁ = x₁ := by simp [x₁, List.append_assoc]
            have hx2_rew : (u₂ ++ m₂ :: b₂) ++ tail₂ = x₂ := by simp [x₂, List.append_assoc]
            have htail_le' : (rs₁.flatMap (fun b => m₁ :: b)).length ≤ k := by
              change tail₁.length ≤ k; omega
            have htail_res := (ih (u₁ ++ m₁ :: b₁) rs₁ (u₂ ++ m₂ :: b₂) rs₂ htail_le' hlen_u'
              (List.length_pos_of_ne_nil h1) (List.length_pos_of_ne_nil h2)
              (fun a ha => by
                simp only [List.mem_append, List.mem_cons] at ha
                rcases ha with ha | rfl | ha
                · exact hu₁ a ha
                · exact le_rfl
                · exact le_of_lt (hb₁_gt a ha))
              (fun a ha => by
                simp only [List.mem_append, List.mem_cons] at ha
                rcases ha with ha | rfl | ha
                · exact hu₂ a ha
                · exact le_rfl
                · exact le_of_lt (hb₂_gt a ha))
              (fun b hb => hb₁ b (List.mem_cons_of_mem b₁ hb))
              (fun b hb => hb₂ b (List.mem_cons_of_mem b₂ hb))
              (fun x y hlt => hcf x y (by omega))).mpr hrs_cf
            rw [hx1_rew, hx2_rew] at htail_res
            refine ⟨htail_res.1, fun i hi hi₁ hi₂ => ?_⟩
            by_cases hlt : i < u₁.length + 1 + b₁.length
            · have hi_b : i - (u₁.length + 1) < b₁.length := by omega
              have hidx1 : u₁.length + 1 + (i - (u₁.length + 1)) = i := by omega
              have hidx2 : u₂.length + 1 + (i - (u₁.length + 1)) = i := by omega
              rw [parentDistanceAt_congr_idx hidx1.symm hi₁ _,
                parentDistanceAt_congr_idx hidx2.symm hi₂ _]
              exact hb_seg (i - (u₁.length + 1)) hi_b
            · by_cases heq : i = u₁.length + 1 + b₁.length
              · subst heq
                have hpd1 := (pd_eq_neg_next_min_iff u₁ b₁ rs₁ m₁ hb₁_gt
                  (u₁.length + 1 + b₁.length) (by omega) hi₁).mpr ⟨h1, rfl⟩
                have hpd2 := (pd_eq_neg_next_min_iff u₂ b₂ rs₂ m₂ hb₂_gt
                  (u₁.length + 1 + b₁.length) (by omega) hi₂).mpr ⟨h2, by omega⟩
                rw [hpd1, hpd2, hu]
              · refine htail_res.2 i ?_ hi₁ hi₂
                simp only [List.length_append, List.length_cons]
                omega

/-- Helper: the last position `i` where `parentDistanceAt w i = 0` is `l.length`, the first
occurrence of the global minimum of `w`. -/
private theorem pd_last_zero_at_first_min {γ : Type*} [LinearOrder γ] (w : List γ) (hw : w ≠ [])
    (l : List γ) (bs : List (List γ))
    (hw_eq : w = l ++ bs.flatMap (fun c => listMin w hw :: c))
    (hbs : 1 ≤ bs.length) (hl : ∀ c ∈ l, listMin w hw < c) :
    (∃ hi : l.length < w.length, parentDistanceAt w ⟨l.length, hi⟩ = 0) ∧
    ∀ (j : Fin w.length), l.length < j.val → parentDistanceAt w j ≠ 0 := by
  rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hbs) with ⟨c, cs, rfl⟩
  have hi : l.length < w.length := by rw [hw_eq]; simp
  have hwl : w[l.length]'hi = listMin w hw := by
    rw [getElem_congr_list hw_eq l.length hi (by simp)]
    simp
  refine ⟨⟨hi, (parentDistanceAt_eq_zero_iff w ⟨l.length, hi⟩).mpr fun j hj => ?_⟩, ?_⟩
  · have hjl : j.val < l.length := hj
    have hwj : w[j.val] = l[j.val] := by
      rw [getElem_congr_list hw_eq j.val j.isLt (by simp; omega)]
      exact List.getElem_append_left hjl
    change w[l.length]'hi < w[j.val]
    rw [hwl, hwj]
    exact hl _ (List.getElem_mem hjl)
  · intro j hj h0
    have hlt := (parentDistanceAt_eq_zero_iff w j).mp h0 ⟨l.length, hi⟩ hj
    change w[j.val] < w[l.length]'hi at hlt
    rw [hwl] at hlt
    exact not_le.mpr hlt (listMin_le w hw (List.getElem_mem j.isLt))

/-- **Faithfulness of the Parent-Distance representation** (`main.tex:306-341`, `428-432`):
two sequences share the same Parent-Distance table if and only if they share the same
Cartesian Forest. -/
theorem parentDistance_eq_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (x : List α) (y : List β) :
    parentDistance x = parentDistance y ↔ cartesianForest x = cartesianForest y := by
  induction hn : x.length using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    cases x with
    | nil =>
      cases y with
      | nil =>
        have h1 : parentDistance ([] : List α) = [] := List.eq_nil_of_length_eq_zero (by simp)
        have h2 : parentDistance ([] : List β) = [] := List.eq_nil_of_length_eq_zero (by simp)
        simp [h1, h2]
      | cons b ys =>
        constructor
        · intro h; have := congrArg List.length h; simp at this
        · intro h
          have h1 := cartesianForest_numNodes ([] : List α)
          have h2 := cartesianForest_numNodes (b :: ys)
          rw [h] at h1; simp at h1 h2; omega
    | cons a xs =>
      cases y with
      | nil =>
        constructor
        · intro h; have := congrArg List.length h; simp at this
        · intro h
          have h1 := cartesianForest_numNodes (a :: xs)
          have h2 := cartesianForest_numNodes ([] : List β)
          rw [h] at h1; simp at h1 h2
      | cons b ys =>
        set x' := a :: xs
        set y' := b :: ys
        have hx : x' ≠ [] := List.cons_ne_nil _ _
        have hy : y' ≠ [] := List.cons_ne_nil _ _
        obtain ⟨l₁, bs₁, hsp₁, hbs₁, hx_eq, hl₁, hbg₁⟩ := splitAtVal_decomp hx
        obtain ⟨l₂, bs₂, hsp₂, hbs₂, hy_eq, hl₂, hbg₂⟩ := splitAtVal_decomp hy
        set m₁ := listMin x' hx
        set m₂ := listMin y' hy
        have hz₁ := pd_last_zero_at_first_min x' hx l₁ bs₁ hx_eq hbs₁ hl₁
        have hz₂ := pd_last_zero_at_first_min y' hy l₂ bs₂ hy_eq hbs₂ hl₂
        cases bs₁ with
        | nil => simp at hbs₁
        | cons r₁ rs₁ =>
          cases bs₂ with
          | nil => simp at hbs₂
          | cons r₂ rs₂ =>
            have hcf₁ := cartesianForest_eq_node hx hsp₁
            have hcf₂ := cartesianForest_eq_node hy hsp₂
            have htail_le : ((r₁ :: rs₁).flatMap (fun c => m₁ :: c)).length ≤ n := by
              have := congrArg List.length hx_eq
              simp only [List.length_append] at this
              omega
            have hl₁_lt : l₁.length < n := by
              have := congrArg List.length hx_eq
              simp only [List.length_append, List.flatMap_cons, List.length_cons] at this
              omega
            constructor
            · intro hpd
              have hlen_xy : x'.length = y'.length := by
                have := congrArg List.length hpd; simpa using this
              have hget_pd : ∀ (i : ℕ) (hi₁ : i < x'.length) (hi₂ : i < y'.length),
                  parentDistanceAt x' ⟨i, hi₁⟩ = parentDistanceAt y' ⟨i, hi₂⟩ := by
                intro i hi₁ hi₂
                have h := congrArg (fun l : List ℤ => l[i]?) hpd
                have hi1 : i < (parentDistance x').length := by simpa using hi₁
                have hi2 : i < (parentDistance y').length := by simpa using hi₂
                rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
                  parentDistance_getElem, parentDistance_getElem] at h
                exact Option.some.inj h
              have hl_len : l₁.length = l₂.length := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · obtain ⟨hi₂, h0₂⟩ := hz₂.1
                  have h0₁ : parentDistanceAt x' ⟨l₂.length, hlen_xy.symm ▸ hi₂⟩ = 0 := by
                    rw [hget_pd _ _ hi₂, h0₂]
                  exact hz₁.2 ⟨l₂.length, hlen_xy.symm ▸ hi₂⟩ hlt h0₁
                · obtain ⟨hi₁, h0₁⟩ := hz₁.1
                  have h0₂ : parentDistanceAt y' ⟨l₁.length, hlen_xy ▸ hi₁⟩ = 0 := by
                    rw [← hget_pd _ hi₁ _, h0₁]
                  exact hz₂.2 ⟨l₁.length, hlen_xy ▸ hi₁⟩ hgt h0₂
              have hl_pd : parentDistance l₁ = parentDistance l₂ := by
                refine List.ext_getElem (by simp [hl_len]) ?_
                intro i hi1 hi2
                have hi : i < l₁.length := by simpa using hi1
                rw [parentDistance_getElem, parentDistance_getElem]
                have hp1 : parentDistanceAt x' ⟨i, by rw [hx_eq]; simp; omega⟩ =
                    parentDistanceAt l₁ ⟨i, hi⟩ := by
                  rw [parentDistanceAt_congr_list hx_eq i _ (by simp; omega)]
                  exact parentDistanceAt_append_left l₁
                    ((r₁ :: rs₁).flatMap (fun c => m₁ :: c)) ⟨i, hi⟩
                have hp2 : parentDistanceAt y' ⟨i, by rw [hy_eq]; simp; omega⟩ =
                    parentDistanceAt l₂ ⟨i, hl_len ▸ hi⟩ := by
                  rw [parentDistanceAt_congr_list hy_eq i _ (by simp; omega)]
                  exact parentDistanceAt_append_left l₂
                    ((r₂ :: rs₂).flatMap (fun c => m₂ :: c)) ⟨i, hl_len ▸ hi⟩
                rw [← hp1, ← hp2]
                exact hget_pd i _ _
              have hl_cf : cartesianForest l₁ = cartesianForest l₂ :=
                (ih l₁.length hl₁_lt l₁ l₂ rfl).mp hl_pd
              have hbs_cf : (r₁ :: rs₁).map cartesianForest = (r₂ :: rs₂).map cartesianForest := by
                refine (sibling_blocks_pd_iff m₁ m₂ n l₁ (r₁ :: rs₁) l₂ (r₂ :: rs₂) htail_le hl_len
                  hbs₁ hbs₂ (fun c hc => le_of_lt (hl₁ c hc)) (fun c hc => le_of_lt (hl₂ c hc))
                  hbg₁ hbg₂ (fun u v hlt => ih u.length hlt u v rfl)).mp ?_
                refine ⟨by rw [← hx_eq, ← hy_eq]; exact hlen_xy, fun i hi hi₁ hi₂ => ?_⟩
                rw [parentDistanceAt_congr_list hx_eq.symm i hi₁ (by rwa [hx_eq]),
                  parentDistanceAt_congr_list hy_eq.symm i hi₂ (by rwa [hy_eq])]
                exact hget_pd i _ _
              simp only [List.map_cons, List.cons.injEq] at hbs_cf
              rw [hcf₁, hcf₂, hl_cf, hbs_cf.1, hbs_cf.2]
            · intro hcf_eq
              rw [hcf₁, hcf₂, CartesianForest.node.injEq] at hcf_eq
              rcases hcf_eq with ⟨hl_cf, hr_cf, hs_cf⟩
              have hrs_map : rs₁.map cartesianForest = rs₂.map cartesianForest := by
                have := congrArg CartesianSibling.toList hs_cf
                simpa using this
              have hbs_map : (r₁ :: rs₁).map cartesianForest = (r₂ :: rs₂).map cartesianForest := by
                simp [hr_cf, hrs_map]
              have hl_len : l₁.length = l₂.length := by
                have h1 := cartesianForest_numNodes l₁
                have h2 := cartesianForest_numNodes l₂
                rw [hl_cf] at h1; omega
              have hl_pd : parentDistance l₁ = parentDistance l₂ :=
                (ih l₁.length hl₁_lt l₁ l₂ rfl).mpr hl_cf
              have hbs_pd := (sibling_blocks_pd_iff m₁ m₂ n l₁ (r₁ :: rs₁) l₂ (r₂ :: rs₂) htail_le
                hl_len hbs₁ hbs₂ (fun c hc => le_of_lt (hl₁ c hc)) (fun c hc => le_of_lt (hl₂ c hc))
                hbg₁ hbg₂ (fun u v hlt => ih u.length hlt u v rfl)).mpr hbs_map
              have hlen_xy : x'.length = y'.length := by
                rw [hx_eq, hy_eq]; exact hbs_pd.1
              refine List.ext_getElem (by simp [hlen_xy]) ?_
              intro i hi1 hi2
              have hi₁ : i < x'.length := by simpa using hi1
              have hi₂ : i < y'.length := by simpa using hi2
              rw [parentDistance_getElem, parentDistance_getElem]
              by_cases hlt : i < l₁.length
              · have hp1 : parentDistanceAt x' ⟨i, hi₁⟩ = parentDistanceAt l₁ ⟨i, hlt⟩ := by
                  rw [parentDistanceAt_congr_list hx_eq i hi₁ (by simp; omega)]
                  exact parentDistanceAt_append_left l₁
                    ((r₁ :: rs₁).flatMap (fun c => m₁ :: c)) ⟨i, hlt⟩
                have hp2 : parentDistanceAt y' ⟨i, hi₂⟩ =
                    parentDistanceAt l₂ ⟨i, hl_len ▸ hlt⟩ := by
                  rw [parentDistanceAt_congr_list hy_eq i hi₂ (by simp; omega)]
                  exact parentDistanceAt_append_left l₂
                    ((r₂ :: rs₂).flatMap (fun c => m₂ :: c)) ⟨i, hl_len ▸ hlt⟩
                rw [hp1, hp2]
                have h := congrArg (fun l : List ℤ => l[i]?) hl_pd
                have hi1' : i < (parentDistance l₁).length := by simpa using hlt
                have hi2' : i < (parentDistance l₂).length := by simpa [hl_len] using hlt
                rw [List.getElem?_eq_getElem hi1', List.getElem?_eq_getElem hi2',
                  parentDistance_getElem, parentDistance_getElem] at h
                exact Option.some.inj h
              · by_cases heq : i = l₁.length
                · subst heq
                  obtain ⟨_, h0₁⟩ := hz₁.1
                  obtain ⟨_, h0₂⟩ := hz₂.1
                  have h0₂' : parentDistanceAt y' ⟨l₁.length, hi₂⟩ = 0 := by
                    simpa [hl_len] using h0₂
                  rw [h0₁, h0₂']
                · have hgt : l₁.length < i := by omega
                  rw [parentDistanceAt_congr_list hx_eq i hi₁ (by rwa [← hx_eq]),
                    parentDistanceAt_congr_list hy_eq i hi₂ (by rwa [← hy_eq])]
                  exact hbs_pd.2 i hgt (by rwa [← hx_eq]) (by rwa [← hy_eq])

/-- `parentDistance x` depends only on `cartesianForest x`. -/
theorem parentDistance_eq_forest {α : Type*} [LinearOrder α] (x : List α) :
    parentDistance x = (cartesianForest x).parentDistance := by
  rw [CartesianForest.parentDistance_eq, parentDistance_eq_iff, cartesianForest_canonicalSeq]

/-! ### Right-to-Left Parent-Distance Faithfulness (`main.tex:474-475`) -/

private theorem intercalate_append_singleton {ε : Type*} (m : ε) :
    ∀ (ls : List (List ε)) (x : List ε), ls ≠ [] →
      List.intercalate [m] (ls ++ [x]) = List.intercalate [m] ls ++ m :: x
  | [], _, hls => absurd rfl hls
  | [e], x, _ => by simp [List.intercalate, List.intersperse]
  | e :: f :: fs, x, _ => by
    have ha : List.intercalate [m] (e :: f :: (fs ++ [x])) =
        e ++ m :: List.intercalate [m] ((f :: fs) ++ [x]) := by
      simp [List.intercalate, List.intersperse]
    have hb : List.intercalate [m] (e :: f :: fs) =
        e ++ m :: List.intercalate [m] (f :: fs) := by
      simp [List.intercalate, List.intersperse]
    simp only [List.cons_append]
    rw [ha, hb, intercalate_append_singleton m (f :: fs) x (List.cons_ne_nil _ _)]
    simp [List.append_assoc]

private theorem reverse_intercalate {ε : Type*} (m : ε) :
    ∀ bs : List (List ε),
      (List.intercalate [m] bs).reverse =
        List.intercalate [m] (bs.reverse.map List.reverse)
  | [] => by simp [List.intercalate]
  | [c] => by simp [List.intercalate]
  | c :: d :: ds => by
    have h1 : List.intercalate [m] (c :: d :: ds) =
        c ++ m :: List.intercalate [m] (d :: ds) := by
      simp [List.intercalate, List.intersperse]
    rw [h1, List.reverse_append, List.reverse_cons, reverse_intercalate m (d :: ds)]
    have hne : ((d :: ds).reverse.map List.reverse) ≠ [] := by simp
    have hrew : ((c :: d :: ds).reverse.map List.reverse) =
        ((d :: ds).reverse.map List.reverse) ++ [c.reverse] := by simp
    rw [hrew, intercalate_append_singleton m _ _ hne]
    simp [List.append_assoc]

private theorem splitAtVal_reverse {ε : Type*} [DecidableEq ε] (m : ε) (w : List ε) :
    splitAtVal m w.reverse = (splitAtVal m w).reverse.map List.reverse := by
  have hint := intercalate_splitAtVal m w
  have hne := splitAtVal_ne_nil m w
  have havoid : ∀ c ∈ (splitAtVal m w).reverse.map List.reverse, m ∉ c := by
    intro c hc
    simp only [List.mem_map, List.mem_reverse] at hc
    rcases hc with ⟨d, hd, rfl⟩
    intro hm'
    exact (mem_of_mem_splitAtVal hd (List.mem_reverse.mp hm')).2 rfl
  have hrew : w.reverse =
      List.intercalate [m] ((splitAtVal m w).reverse.map List.reverse) := by
    rw [← reverse_intercalate, hint]
  rw [hrew]
  exact splitAtVal_of_blocks _ (by simp [hne]) havoid

private theorem cartesianForest_reverse_imp {γ δ : Type*} [LinearOrder γ] [LinearOrder δ] :
    ∀ (n : ℕ) (u : List γ) (v : List δ),
      u.length = n → cartesianForest u = cartesianForest v →
      cartesianForest u.reverse = cartesianForest v.reverse := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hn hcf
    cases u with
    | nil =>
      cases v with
      | nil => simp
      | cons b vs =>
        have h1 := cartesianForest_numNodes ([] : List γ)
        have h2 := cartesianForest_numNodes (b :: vs)
        rw [hcf] at h1; simp at h1 h2; omega
    | cons a us =>
      cases v with
      | nil =>
        have h1 := cartesianForest_numNodes (a :: us)
        have h2 := cartesianForest_numNodes ([] : List δ)
        rw [hcf] at h1; simp at h1 h2
      | cons b vs =>
        set u' := a :: us
        set v' := b :: vs
        have hu : u' ≠ [] := List.cons_ne_nil _ _
        have hv : v' ≠ [] := List.cons_ne_nil _ _
        have hur : u'.reverse ≠ [] := by simp [u']
        have hvr : v'.reverse ≠ [] := by simp [v']
        set mu := listMin u' hu
        set mv := listMin v' hv
        have hmu_rev : listMin u'.reverse hur = mu :=
          listMin_eq_of_mem_of_le hur (List.mem_reverse.mpr (listMin_mem u' hu))
            (fun c hc => listMin_le u' hu (List.mem_reverse.mp hc))
        have hmv_rev : listMin v'.reverse hvr = mv :=
          listMin_eq_of_mem_of_le hvr (List.mem_reverse.mpr (listMin_mem v' hv))
            (fun c hc => listMin_le v' hv (List.mem_reverse.mp hc))
        have hlen2u : 2 ≤ (splitAtVal mu u').length :=
          two_le_length_splitAtVal (listMin_mem u' hu)
        have hlen2v : 2 ≤ (splitAtVal mv v').length :=
          two_le_length_splitAtVal (listMin_mem v' hv)
        cases hspu : splitAtVal mu u' with
        | nil => rw [hspu] at hlen2u; simp at hlen2u
        | cons lu tu =>
          cases tu with
          | nil => rw [hspu] at hlen2u; simp at hlen2u
          | cons ru rsu =>
            cases hspv : splitAtVal mv v' with
            | nil => rw [hspv] at hlen2v; simp at hlen2v
            | cons lv tv =>
              cases tv with
              | nil => rw [hspv] at hlen2v; simp at hlen2v
              | cons rv rsv =>
                rw [cartesianForest_eq_node hu hspu, cartesianForest_eq_node hv hspv,
                  CartesianForest.node.injEq] at hcf
                rcases hcf with ⟨hl_cf, hr_cf, hs_cf⟩
                have hrs_map : rsu.map cartesianForest = rsv.map cartesianForest := by
                  have := congrArg CartesianSibling.toList hs_cf
                  simpa using this
                have hall_map : (splitAtVal mu u').map cartesianForest =
                    (splitAtVal mv v').map cartesianForest := by
                  rw [hspu, hspv]; simp [hl_cf, hr_cf, hrs_map]
                have hrev_map :
                    ((splitAtVal mu u').reverse.map List.reverse).map cartesianForest =
                    ((splitAtVal mv v').reverse.map List.reverse).map cartesianForest := by
                  have hlen_sp : (splitAtVal mu u').length = (splitAtVal mv v').length := by
                    have := congrArg List.length hall_map; simpa using this
                  refine List.ext_getElem (by simp [hlen_sp]) ?_
                  intro i hi1 hi2
                  simp only [List.getElem_map, List.getElem_reverse]
                  set j := (splitAtVal mu u').length - 1 - i
                  have hj1 : j < (splitAtVal mu u').length := by simp at hi1; omega
                  have hj2 : j < (splitAtVal mv v').length := by omega
                  have hcf_j : cartesianForest ((splitAtVal mu u')[j]'hj1) =
                      cartesianForest ((splitAtVal mv v')[j]'hj2) := by
                    have h := congrArg (fun l : List CartesianForest => l[j]?) hall_map
                    simp only [List.getElem?_map, List.getElem?_eq_getElem hj1,
                      List.getElem?_eq_getElem hj2, Option.map_some, Option.some.injEq] at h
                    exact h
                  have hj_lt : ((splitAtVal mu u')[j]'hj1).length < n :=
                    hn ▸ length_lt_of_mem_splitAtVal (listMin_mem u' hu) (List.getElem_mem hj1)
                  have hidx2 : (splitAtVal mv v').length - 1 - i = j := by omega
                  simpa [hidx2] using ih _ hj_lt _ _ rfl hcf_j
                have hsp_ur : splitAtVal (listMin u'.reverse hur) u'.reverse =
                    (splitAtVal mu u').reverse.map List.reverse := by
                  rw [hmu_rev, splitAtVal_reverse]
                have hsp_vr : splitAtVal (listMin v'.reverse hvr) v'.reverse =
                    (splitAtVal mv v').reverse.map List.reverse := by
                  rw [hmv_rev, splitAtVal_reverse]
                have h2ur : 2 ≤ ((splitAtVal mu u').reverse.map List.reverse).length := by
                  simpa using hlen2u
                have h2vr : 2 ≤ ((splitAtVal mv v').reverse.map List.reverse).length := by
                  simpa using hlen2v
                cases h1 : (splitAtVal mu u').reverse.map List.reverse with
                | nil => rw [h1] at h2ur; simp at h2ur
                | cons a1 t1 =>
                  cases t1 with
                  | nil => rw [h1] at h2ur; simp at h2ur
                  | cons b1 c1 =>
                    cases h2 : (splitAtVal mv v').reverse.map List.reverse with
                    | nil => rw [h2] at h2vr; simp at h2vr
                    | cons a2 t2 =>
                      cases t2 with
                      | nil => rw [h2] at h2vr; simp at h2vr
                      | cons b2 c2 =>
                        rw [h1] at hsp_ur hrev_map
                        rw [h2] at hsp_vr hrev_map
                        rw [cartesianForest_eq_node hur hsp_ur, cartesianForest_eq_node hvr hsp_vr]
                        simp only [List.map_cons, List.cons.injEq] at hrev_map
                        rw [hrev_map.1, hrev_map.2.1, hrev_map.2.2]

/-- Reversing sequences preserves Cartesian Forest equivalence. -/
theorem cartesianForest_reverse_eq_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (x : List α) (y : List β) :
    cartesianForest x.reverse = cartesianForest y.reverse ↔
      cartesianForest x = cartesianForest y :=
  ⟨fun h => by simpa using cartesianForest_reverse_imp x.reverse.length x.reverse y.reverse rfl h,
   cartesianForest_reverse_imp x.length x y rfl⟩

/-- Faithfulness of the right-to-left Parent-Distance representation (`main.tex:474-475`). -/
theorem parentDistanceRL_eq_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (x : List α) (y : List β) :
    parentDistanceRL x = parentDistanceRL y ↔ cartesianForest x = cartesianForest y := by
  rw [parentDistanceRL_eq, parentDistanceRL_eq, List.reverse_inj, parentDistance_eq_iff,
    cartesianForest_reverse_eq_iff]

end Papers.arxiv_2506_02704
