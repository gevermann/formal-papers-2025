module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00148.Defs

/-!
# A Non-Monotone Easy Function (Section 4.4, Theorem 4.7)

This module formalizes Section 4.4 (`app:nonmoneasy`, Theorem 4.7) of *Sensitivity and Query
Complexity under Uncertainty* (`arXiv:2507.00148`): for every `n ≥ 1`, `f_n` on
`n + 2^{n+1} - 1` variables is non-monotone (`nonMonEasyFun_nonMonotone`), non-degenerate
(`nonMonEasyFun_nonDegenerate`), and satisfies `D_u(f_n) = 2n + 1` (`nonMonEasyFun_uDepth_eq`).
-/

public section

namespace Papers.arxiv_2507_00148

open Finset

/-! ## Section 4.4: A Non-Monotone Easy Function (`app:nonmoneasy`, Theorem 4.7) -/

/-- Index equivalence for `nonMonEasyFun n`. -/
private noncomputable def nonMonEasyIdxEquiv (n : ℕ) :
    NonMonEasyIdx n ≃ Fin (n + (2 ^ (n + 1) - 1)) :=
  (Fintype.equivFin (NonMonEasyIdx n)).trans (Equiv.cast (by rw [card_nonMonEasyIdx]))

/-- Selector part of an input to `nonMonEasyFun n`. -/
private noncomputable def nmeSel {n : ℕ} (x : K3String (n + (2 ^ (n + 1) - 1))) : K3String n :=
  fun i => x (nonMonEasyIdxEquiv n (Sum.inl i))

/-- Tree-data part of an input to `nonMonEasyFun n`. -/
private noncomputable def nmeData {n : ℕ} (x : K3String (n + (2 ^ (n + 1) - 1))) :
    (j : Fin (n + 1)) → (Fin j.val → Bool) → K3 :=
  fun j v => x (nonMonEasyIdxEquiv n (Sum.inr ⟨j, v⟩))

/-- Build a `nonMonEasyFun n` input from selector `s` and tree data `y`. -/
private noncomputable def mkNme {n : ℕ} (s : K3String n)
    (y : (j : Fin (n + 1)) → (Fin j.val → Bool) → K3) : K3String (n + (2 ^ (n + 1) - 1)) :=
  fun k => match (nonMonEasyIdxEquiv n).symm k with
    | Sum.inl i => s i
    | Sum.inr ⟨j, v⟩ => y j v

/-- **Theorem 4.7 (Part 1)**: `f_n` is non-monotone for every `n ≥ 1`. -/
theorem nonMonEasyFun_nonMonotone (n : ℕ) (hn : 1 ≤ n) :
    ¬ IsMonotoneBool (nonMonEasyFun n) := by
  intro hmono
  -- Set all tree variables `y` to `0` EXCEPT `y_{0^1} = 1` (the `s_0 = 0` child) and `y_{0} = 0`!
  -- Wait: for `s = 0^n` and `y_{()} = 0`, `y_{0, ...} = 1` (all `j ≥ 1` with `v 0 = false` set to
  -- `1`),
  -- `f_n(0^n, y) = 0 || 1 = 1`!
  -- Increasing `s_0` from `0` to `1` gives `f_n(1 0^{n-1}, y) = 0 && ... = 0`, contradicting
  -- monotonicity!
  let y : (j : Fin (n + 1)) → (Fin j.val → Bool) → Bool := fun j _ => decide (0 < j.val)
  let x0 : Cslib.BitString (n + (2 ^ (n + 1) - 1)) := fun k =>
    match (nonMonEasyIdxEquiv n).symm k with
    | Sum.inl _ => false
    | Sum.inr ⟨j, v⟩ => y j v
  let x1 : Cslib.BitString (n + (2 ^ (n + 1) - 1)) := fun k =>
    match (nonMonEasyIdxEquiv n).symm k with
    | Sum.inl i => decide (i = ⟨0, hn⟩)
    | Sum.inr ⟨j, v⟩ => y j v
  have hle : ∀ k, x0 k = true → x1 k = true := fun k hk => by
    cases h : (nonMonEasyIdxEquiv n).symm k with
    | inl i => simp [x0, h] at hk
    | inr p => simpa [x0, x1, h] using hk
  have hallTrue : ∀ (m : ℕ) (s : Fin m → Bool)
      (y' : (j : Fin (m + 1)) → (Fin j.val → Bool) → Bool),
      (∀ j v, y' j v = true) → nonMonEasyEval m s y' = true := by
    intro m
    induction m with
    | zero => intro s y' h; exact h _ _
    | succ r ih =>
      intro s y' h
      simp only [nonMonEasyEval_succ, h ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0]
      cases s 0 <;> simp [ih _ _ fun _ _ => h _ _]
  have hval : ∀ m (s : Fin m → Bool) (y' : (j : Fin (m + 1)) → (Fin j.val → Bool) → Bool),
      (∀ j v, 0 < j.val → y' j v = true) →
      (∀ v, y' ⟨0, Nat.zero_lt_succ _⟩ v = false) →
      nonMonEasyEval m s y' =
        match m with
        | 0 => false
        | _ + 1 => if s 0 = false then true else false := by
    intro m
    cases m with
    | zero => intro _ _ _ h0; exact h0 _
    | succ m =>
      intro s y' hpos h0
      simp only [nonMonEasyEval_succ, h0 Fin.elim0]
      have hsub : nonMonEasyEval m (fun i => s i.succ)
          (fun j v => y' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.cons false v)) = true :=
        hallTrue m _ _ fun j v => hpos _ _ (Nat.succ_pos j.val)
      cases hs0 : s 0
      · simp [hsub]
      · rfl
  have hx0 : nonMonEasyFun n x0 = true := by
    change nonMonEasyEval n (fun i => x0 (nonMonEasyIdxEquiv n (Sum.inl i)))
      (fun j v => x0 (nonMonEasyIdxEquiv n (Sum.inr ⟨j, v⟩))) = true
    have h0 := hval n (fun i => x0 (nonMonEasyIdxEquiv n (Sum.inl i)))
      (fun j v => x0 (nonMonEasyIdxEquiv n (Sum.inr ⟨j, v⟩)))
      (fun j v hj => by simpa [x0, y] using hj) (fun v => by simp [x0, y])
    rw [h0]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [x0]
  have hx1 : nonMonEasyFun n x1 = false := by
    change nonMonEasyEval n (fun i => x1 (nonMonEasyIdxEquiv n (Sum.inl i)))
      (fun j v => x1 (nonMonEasyIdxEquiv n (Sum.inr ⟨j, v⟩))) = false
    have h1 := hval n (fun i => x1 (nonMonEasyIdxEquiv n (Sum.inl i)))
      (fun j v => x1 (nonMonEasyIdxEquiv n (Sum.inr ⟨j, v⟩)))
      (fun j v hj => by simpa [x1, y] using hj) (fun v => by simp [x1, y])
    rw [h1]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [x1]
  have := hmono x0 x1 hle hx0
  rw [hx1] at this; cases this

/-- Helper: flipping `y_{v}` at a single `(j, v)` changes `nonMonEasyEval n s y` when `s` follows
path `v` and all earlier `y` along `v` are neutral (`false` at OR, `true` at AND). -/
private theorem nonMonEasyEval_sensitive_y :
    ∀ (n : ℕ) (j : Fin (n + 1)) (v : Fin j.val → Bool),
      ∃ (s : Fin n → Bool) (y : (k : Fin (n + 1)) → (Fin k.val → Bool) → Bool),
        nonMonEasyEval n s (fun k u => if h : k = j then if u =
          h ▸ v then !y k u else y k u else y k u) ≠
          nonMonEasyEval n s y := by
  intro n
  induction n with
  | zero =>
    intro j v
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hj
    refine ⟨Fin.elim0, fun _ _ => false, ?_⟩
    simp [nonMonEasyEval_zero, Subsingleton.elim v Fin.elim0]
  | succ m ih =>
    intro j v
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
      subst hj
      -- Set `s 0 = false`, `y_{()} = false`, and all deeper `y` to `false`: flipping `y_{()}` flips
      -- `0 || 0` to `1 || 0`!
      refine ⟨fun _ => false, fun _ _ => false, ?_⟩
      have h0 : nonMonEasyEval m (fun _ => false) (fun _ _ => false) = false := by
        clear ih v
        induction m with
        | zero => rfl
        | succ r ihr => simp [nonMonEasyEval_succ, ihr]
      simp [nonMonEasyEval_succ, h0, Subsingleton.elim v Fin.elim0]
    · -- `j.val = k + 1`: branch on `b = v 0`!
      let b : Bool := v ⟨0, by omega⟩
      let j' : Fin (m + 1) := ⟨j.val - 1, by omega⟩
      let v' : Fin j'.val → Bool := fun i =>
        v ⟨i.val + 1, by have hi := i.isLt; dsimp [j'] at hi; omega⟩
      obtain ⟨s', y', hflip⟩ := ih j' v'
      let s : Fin (m + 1) → Bool := Fin.cons b s'
      let y : (k : Fin (m + 1 + 1)) → (Fin k.val → Bool) → Bool := fun k u =>
        if hk : k.val = 0 then b
        else if u ⟨0, by omega⟩ = b then
          y' ⟨k.val - 1, by omega⟩
            (fun i => u ⟨i.val + 1, by have hi := i.isLt; dsimp at hi; omega⟩)
        else false
      refine ⟨s, y, ?_⟩
      -- On `s 0 = b`, `y ⟨0⟩ = b` is neutral for `op_b` (`false || r = r`, `true && r = r`)!
      have hsame_branch : (fun (k : Fin (m + 1)) (u : Fin k.val → Bool) =>
          y ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ (Fin.cons b u)) = y' := by
        funext k u
        have hc0 : Fin.cons (α := fun _ => Bool) b u ⟨0, Nat.zero_lt_succ _⟩ = b := rfl
        simp only [y, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, hc0, ↓reduceIte]
        have h1 : ∀ (k' : Fin (m + 1)) (hk' : k'.val = k.val) (u' : Fin k'.val → Bool),
            (∀ i : Fin k'.val, u' i = u ⟨i.val, hk' ▸ i.isLt⟩) → y' k' u' = y' k u := by
          rintro k' hk' u' hu'
          have he : k' = k := Fin.ext hk'
          subst he
          exact congrArg (y' k') (funext hu')
        exact h1 _ (by dsimp) _ (fun i => rfl)
      have hcast : ∀ (k : Fin (m + 2)) (hk : k = j) (i : Fin k.val),
          (hk ▸ v : Fin k.val → Bool) i = v ⟨i.val, by rw [← hk]; exact i.isLt⟩ := by
        rintro _ rfl _; rfl
      have hflip_branch : (fun (k : Fin (m + 1)) (u : Fin k.val → Bool) =>
          (if h : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (m + 2)) = j then
            if Fin.cons b u = h ▸ v then !y ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ (Fin.cons b u)
            else y ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ (Fin.cons b u)
          else y ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ (Fin.cons b u))) =
          (fun k u => if h : k = j' then if u = h ▸ v' then !y' k u else y' k u else y' k u) := by
        funext k u
        by_cases hkj : k = j'
        · subst hkj
          have heq : (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (m + 2)) = j :=
            Fin.ext (by dsimp [j']; omega)
          simp only [heq, ↓reduceDIte]
          have hiff : (Fin.cons b u = heq ▸ v) ↔ u = v' := by
            constructor
            · intro h; funext i
              have hi := congrFun h ⟨i.val + 1, by have := i.isLt; dsimp [j'] at this ⊢; omega⟩
              rw [hcast _ heq] at hi
              exact hi
            · intro h; subst h; funext i
              rw [hcast _ heq]
              cases i using Fin.cases with
              | zero => rfl
              | succ r => rfl
          by_cases hu : u = v'
          · subst hu
            have hcons : Fin.cons b v' = heq ▸ v := hiff.mpr rfl
            rw [hcons]; simp only [↓reduceIte, ← hcons]
            exact congrArg Bool.not (congrFun (congrFun hsame_branch j') v')
          · have hcons : ¬ (Fin.cons b u = heq ▸ v) := fun h => hu (hiff.mp h)
            simp only [hcons, hu, ↓reduceIte]
            exact congrFun (congrFun hsame_branch j') u
        · have hne : (⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ : Fin (m + 2)) ≠ j := fun h =>
            hkj (Fin.ext (by have := congrArg Fin.val h; dsimp [j'] at *; omega))
          simp only [hne, hkj, ↓reduceDIte]
          exact congrFun (congrFun hsame_branch k) u
      have hroot_same : (if h : (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)) = j then
          if Fin.elim0 =
            h ▸ v then !y ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0 else y ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0
          else y ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0) = b := by
        have hne : (⟨0, Nat.zero_lt_succ _⟩ : Fin (m + 2)) ≠ j :=
          fun h => hj0 (congrArg Fin.val h).symm
        simp only [hne, ↓reduceDIte, y, ↓reduceDIte]
      have hs0 : s 0 = b := rfl
      have hst : (fun i => s i.succ) = s' := rfl
      have hroot_y : y ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0 = b := rfl
      cases hb : b
      · rw [hb] at hsame_branch hflip_branch hroot_same
        simp only [nonMonEasyEval_succ, hs0, hb, ↓reduceIte, hroot_same, hst,
          hsame_branch,
          hflip_branch, Bool.false_or]
        simp only [hroot_y, hb, Bool.false_or]
        exact hflip
      · rw [hb] at hsame_branch hflip_branch hroot_same
        simp only [nonMonEasyEval_succ, hs0, hb, Bool.true_eq_false,
          ↓reduceIte, hroot_same, hst,
          hsame_branch, hflip_branch, Bool.true_and]
        simp only [hroot_y, hb, Bool.true_and]
        exact hflip

/-- **Theorem 4.7 (Part 2)**: `f_n` is non-degenerate for every `n`. -/
theorem nonMonEasyFun_nonDegenerate (n : ℕ) : IsNonDegenerate (nonMonEasyFun n) := by
  intro k
  cases hk : (nonMonEasyIdxEquiv n).symm k with
  | inl i =>
    -- Flipping selector bit `s_i`: choose `s = 0^n`, `y_{0^j} = 0` for `j < i`, `y_{0^i} = 0`,
    -- `y_{0^i 0 ...} = 1` (so `s_i = 0` gives `0 || 1 = 1`), and `y_{0^i 1 ...} = 0` (`s_i = 1`
    -- gives `0 && 0 = 0`)!
    -- Even simpler: prove inductively on `n` that every selector coordinate `i` is sensitive!
    have hsel : ∀ (m : ℕ) (i : Fin m),
        ∃ (s : Fin m → Bool) (y : (j : Fin (m + 1)) → (Fin j.val → Bool) → Bool),
          nonMonEasyEval m (Function.update s i (!s i)) y ≠ nonMonEasyEval m s y := by
      intro m
      induction m with
      | zero => intro i; exact i.elim0
      | succ m ih =>
        intro i
        cases i using Fin.cases with
        | zero =>
          -- Flip `s 0` from `false` to `true`: set `y ⟨0⟩ = false` and all `y ⟨j+1⟩ = true`.
          refine ⟨fun _ => false, fun j _ => decide (0 < j.val), ?_⟩
          have h1 : nonMonEasyEval m (fun _ => false) (fun _ _ => true) = true := by
            clear ih; induction m with
            | zero => rfl
            | succ r ihr => simp [nonMonEasyEval_succ, ihr]
          have h1' : nonMonEasyEval m (fun _ => false)
              (fun j _ => decide (0 < j.val + 1)) = true := by
            simpa [Nat.zero_lt_succ] using h1
          simp only [nonMonEasyEval_succ, lt_self_iff_false, decide_false,
            Function.update_self, Bool.not_false, Bool.true_eq_false, ↓reduceIte, Bool.false_and,
            Bool.false_or]
          simpa using h1'
        | succ i' =>
          obtain ⟨s', y', hflip⟩ := ih i'
          let s : Fin (m + 1) → Bool := Fin.cons false s'
          let y : (j : Fin (m + 2)) → (Fin j.val → Bool) → Bool := fun j u =>
            if hj : j.val = 0 then false
            else y' ⟨j.val - 1, by omega⟩
              (fun r => u ⟨r.val + 1, by have hr := r.isLt; dsimp at hr; omega⟩)
          refine ⟨s, y, ?_⟩
          have hupd : Function.update s i'.succ (!s i'.succ) =
            Fin.cons false (Function.update s' i' (!s' i')) := by
            funext r; cases r using Fin.cases with
            | zero =>
              rw [Function.update_of_ne (Fin.succ_ne_zero i').symm]; rfl
            | succ r' => by_cases hr : r' = i' <;> simp [s, hr]
          rw [hupd]
          have hbr : (fun (j : Fin (m + 1)) (u : Fin j.val → Bool) =>
              y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.cons false u)) = y' := by
            funext j u
            simp only [y, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte]
            have h1 : ∀ (j' : Fin (m + 1)) (hj' : j'.val = j.val) (u' : Fin j'.val → Bool),
                (∀ r : Fin j'.val, u' r = u ⟨r.val, hj' ▸ r.isLt⟩) → y' j' u' = y' j u := by
              rintro j' hj' u' hu'
              have he : j' = j := Fin.ext hj'
              subst he
              exact congrArg (y' j') (funext hu')
            exact h1 _ (by dsimp) _ (fun r => rfl)
          have hroot0 : y ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0 = false := rfl
          have ht1 : (fun i => (Fin.cons (α := fun _ => Bool) false
              (Function.update s' i' (!s' i'))) i.succ) = Function.update s' i' (!s' i') := rfl
          have ht2 : (fun i => s i.succ) = s' := rfl
          simp only [nonMonEasyEval_succ, Fin.cons_zero, ↓reduceIte, hroot0,
            ht1, ht2, hbr,
            Bool.false_or]
          exact hflip
    obtain ⟨s, y, hflip⟩ := hsel n i
    let x : Cslib.BitString (n + (2 ^ (n + 1) - 1)) := fun m =>
      match (nonMonEasyIdxEquiv n).symm m with
      | Sum.inl r => s r
      | Sum.inr ⟨j, v⟩ => y j v
    refine ⟨x, ?_⟩
    have hupd : Function.update x k (!x k) = fun m =>
        match (nonMonEasyIdxEquiv n).symm m with
        | Sum.inl r => Function.update s i (!s i) r
        | Sum.inr ⟨j, v⟩ => y j v := by
      funext m
      by_cases hmk : m = k
      · subst hmk; simp [x, hk]
      · simp only [Function.update_of_ne hmk, x]
        cases hs : (nonMonEasyIdxEquiv n).symm m with
        | inr _ => rfl
        | inl r =>
          have hri : r ≠ i :=
            fun h => hmk ((nonMonEasyIdxEquiv n).symm.injective (hs.trans (h ▸ hk.symm)))
          simp [hri]
    have hs_eq : (fun r => x (nonMonEasyIdxEquiv n (Sum.inl r))) = s := by funext r; simp [x]
    have hy_eq : (fun j v => x (nonMonEasyIdxEquiv n (Sum.inr ⟨j, v⟩))) = y := by
      funext j v; simp [x]
    have hs_upd : (fun r => Function.update x k (!x k) (nonMonEasyIdxEquiv n (Sum.inl r))) =
        Function.update s i (!s i) := by rw [hupd]; funext r; simp
    have hy_upd : (fun j v => Function.update x k (!x k) (nonMonEasyIdxEquiv n (Sum.inr ⟨j, v⟩))) =
      y := by
      rw [hupd]; funext j v; simp
    have hL : nonMonEasyFun n (Function.update x k (!x k)) =
        nonMonEasyEval n (Function.update s i (!s i)) y :=
      congrArg₂ (nonMonEasyEval n) hs_upd hy_upd
    have hR : nonMonEasyFun n x = nonMonEasyEval n s y :=
      congrArg₂ (nonMonEasyEval n) hs_eq hy_eq
    rw [hL, hR]
    exact hflip
  | inr p =>
    rcases p with ⟨j, v⟩
    obtain ⟨s, y, hflip⟩ := nonMonEasyEval_sensitive_y n j v
    let x : Cslib.BitString (n + (2 ^ (n + 1) - 1)) := fun m =>
      match (nonMonEasyIdxEquiv n).symm m with
      | Sum.inl r => s r
      | Sum.inr ⟨j', v'⟩ => y j' v'
    refine ⟨x, ?_⟩
    have hupd : Function.update x k (!x k) = fun m =>
        match (nonMonEasyIdxEquiv n).symm m with
        | Sum.inl r => s r
        | Sum.inr ⟨j', v'⟩ =>
          if h : j' = j then if v' = h ▸ v then !y j' v' else y j' v' else y j' v' := by
      funext m
      by_cases hmk : m = k
      · subst hmk; simp [x, hk]
      · simp only [Function.update_of_ne hmk, x]
        cases hs : (nonMonEasyIdxEquiv n).symm m with
        | inl _ => rfl
        | inr p =>
          rcases p with ⟨pj, pv⟩
          by_cases hpj : pj = j
          · subst hpj
            have hne : pv ≠ v := fun h => hmk ((nonMonEasyIdxEquiv n).symm.injective (by
              rw [hs, hk]; congr 1; exact Sigma.ext rfl (heq_of_eq h)))
            simp [hne]
          · simp [hpj]
    have hs_eq : (fun r => x (nonMonEasyIdxEquiv n (Sum.inl r))) = s := by funext r; simp [x]
    have hy_eq : (fun j' v' => x (nonMonEasyIdxEquiv n (Sum.inr ⟨j', v'⟩))) = y := by
      funext j' v'; simp [x]
    have hs_upd : (fun r => Function.update x k (!x k) (nonMonEasyIdxEquiv n (Sum.inl r))) = s := by
      rw [hupd]; funext r; simp
    have hy_upd : (fun j' v' => Function.update x k (!x k) (nonMonEasyIdxEquiv n (Sum.inr ⟨j',
      v'⟩))) =
        (fun j' v' => if h : j' = j then if v' =
          h ▸ v then !y j' v' else y j' v' else y j' v') := by
      rw [hupd]; funext j' v'; simp
    have hL : nonMonEasyFun n (Function.update x k (!x k)) =
        nonMonEasyEval n s (fun j' v' => if h : j' = j then if v' =
          h ▸ v then !y j' v' else y j' v' else y j' v') :=
      congrArg₂ (nonMonEasyEval n) hs_upd hy_upd
    have hR : nonMonEasyFun n x = nonMonEasyEval n s y :=
      congrArg₂ (nonMonEasyEval n) hs_eq hy_eq
    rw [hL, hR]
    exact hflip

/-- Hazard-free evaluation of `nonMonEasyFun n` on `K3` inputs (recursive on `n`, matching the
9-case structure of Figure 1). -/
private theorem hazardFreeExt_nonMonEasy :
    ∀ (n : ℕ) (s : K3String n) (y : (j : Fin (n + 1)) → (Fin j.val → Bool) → K3),
      hazardFreeExt (nonMonEasyFun n) (mkNme s y) =
        match n, s, y with
        | 0, _, y => y ⟨0, Nat.zero_lt_one⟩ Fin.elim0
        | m + 1, s, y =>
          let root := y ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0
          let sT : K3String m := fun i => s i.succ
          let yB (b : Bool) : (j : Fin (m + 1)) → (Fin j.val → Bool) → K3 :=
            fun j v => y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.cons b v)
          let r0 := hazardFreeExt (nonMonEasyFun m) (mkNme sT (yB false))
          let r1 := hazardFreeExt (nonMonEasyFun m) (mkNme sT (yB true))
          let v0 := root ⊔ r0
          let v1 := root ⊓ r1
          match s 0 with
          | .false => v0
          | .true => v1
          | .unknown => if v0 = v1 then v0 else .unknown := by
  intro n
  induction n with
  | zero =>
    intro s y
    dsimp only
    cases hy : y (0 : Fin 1) Fin.elim0 with
    | false =>
      change hazardFreeExt (nonMonEasyFun 0) (mkNme s y) = y (0 : Fin 1) Fin.elim0
      rw [hy, hazardFreeExt_eq_false_iff]
      intro z hz
      rw [nonMonEasyFun_apply]
      simp only [nonMonEasyEval_zero]
      exact mem_resolutions_iff.mp hz (nonMonEasyIdxEquiv 0 (Sum.inr ⟨⟨0, Nat.zero_lt_one⟩,
        Fin.elim0⟩))
        false (by simp [mkNme, hy])
    | true =>
      change hazardFreeExt (nonMonEasyFun 0) (mkNme s y) = y (0 : Fin 1) Fin.elim0
      rw [hy, hazardFreeExt_eq_true_iff]
      intro z hz
      rw [nonMonEasyFun_apply]
      simp only [nonMonEasyEval_zero]
      exact mem_resolutions_iff.mp hz (nonMonEasyIdxEquiv 0 (Sum.inr ⟨⟨0, Nat.zero_lt_one⟩,
        Fin.elim0⟩))
        true (by simp [mkNme, hy])
    | unknown =>
      change hazardFreeExt (nonMonEasyFun 0) (mkNme s y) = y (0 : Fin 1) Fin.elim0
      rw [hy, hazardFreeExt_eq_unknown_iff]
      refine ⟨⟨fun _ => false, mem_resolutions_iff.mpr fun k b hk => ?_,
          by rw [nonMonEasyFun_apply]; rfl⟩,
        ⟨fun _ => true, mem_resolutions_iff.mpr fun k b hk => ?_,
          by rw [nonMonEasyFun_apply]; rfl⟩⟩
      · cases hs : (nonMonEasyIdxEquiv 0).symm k with
        | inl i => exact i.elim0
        | inr p =>
          rcases p with ⟨pj, pv⟩
          have hp0 : (⟨pj, pv⟩ : Σ j : Fin 1, Fin j.val → Bool) =
              ⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0⟩ := by
            have hpj : pj = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
            subst hpj; exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
          rw [hp0] at hs; simp [mkNme, hs, hy] at hk
      · cases hs : (nonMonEasyIdxEquiv 0).symm k with
        | inl i => exact i.elim0
        | inr p =>
          rcases p with ⟨pj, pv⟩
          have hp0 : (⟨pj, pv⟩ : Σ j : Fin 1, Fin j.val → Bool) =
              ⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0⟩ := by
            have hpj : pj = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
            subst hpj; exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
          rw [hp0] at hs; simp [mkNme, hs, hy] at hk
  | succ m ih =>
    intro s y
    -- Note that the root variable `y_{()}` and the `s 0 = false` / `s 0 = true` subtrees act on
    -- DISJOINT variable sets! So every pair of resolutions `(res_root, res_sT, res_left,
    -- res_right)`
    -- combines independently into a resolution of `mkNme s y`!
    set root := y ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0
    set sT : K3String m := fun i => s i.succ
    set yB : Bool → (j : Fin (m + 1)) → (Fin j.val → Bool) → K3 :=
      fun b j v => y ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.cons b v)
    set r0 := hazardFreeExt (nonMonEasyFun m) (mkNme sT (yB false))
    set r1 := hazardFreeExt (nonMonEasyFun m) (mkNme sT (yB true))
    -- Express `nonMonEasyFun (m + 1) z` as `if zs0 = false then zroot || f_m(zL) else zroot &&
    -- f_m(zR)`.
    -- Project any Boolean input `z` to `(zs0, zroot, zL, zR)`:
    let projL (z : Cslib.BitString (m + 1 + (2 ^ (m + 2) - 1))) : Cslib.BitString (m + (2 ^ (m +
      1) - 1)) :=
      fun k => match (nonMonEasyIdxEquiv m).symm k with
        | Sum.inl i => z (nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ))
        | Sum.inr ⟨j, v⟩ => z (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨j.val +
          1, Nat.succ_lt_succ j.isLt⟩, Fin.cons false v⟩))
    let projR (z : Cslib.BitString (m + 1 + (2 ^ (m + 2) - 1))) : Cslib.BitString (m + (2 ^ (m +
      1) - 1)) :=
      fun k => match (nonMonEasyIdxEquiv m).symm k with
        | Sum.inl i => z (nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ))
        | Sum.inr ⟨j, v⟩ => z (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨j.val +
          1, Nat.succ_lt_succ j.isLt⟩, Fin.cons true v⟩))
    have hproj_eval : ∀ z : Cslib.BitString (m + 1 + (2 ^ (m + 2) - 1)),
        nonMonEasyFun (m + 1) z =
          if z (nonMonEasyIdxEquiv (m + 1) (Sum.inl 0)) = false
          then z (nonMonEasyIdxEquiv (m +
            1) (Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩)) || nonMonEasyFun m (projL z)
          else z (nonMonEasyIdxEquiv (m +
            1) (Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩)) && nonMonEasyFun m (projR z) :=
              fun z => by
      rw [nonMonEasyFun_apply]
      simp only [nonMonEasyEval_succ]
      have hL : (fun i => z (nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ))) =
          (fun i => projL z (nonMonEasyIdxEquiv m (Sum.inl i))) := by funext i; simp [projL]
      have hLy : (fun j v => z (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨j.val +
        1, Nat.succ_lt_succ j.isLt⟩, Fin.cons false v⟩))) =
          (fun j v => projL z (nonMonEasyIdxEquiv m (Sum.inr ⟨j, v⟩))) := by
            funext j v; simp [projL]
      have hR : (fun i => z (nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ))) =
          (fun i => projR z (nonMonEasyIdxEquiv m (Sum.inl i))) := by funext i; simp [projR]
      have hRy : (fun j v => z (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨j.val +
        1, Nat.succ_lt_succ j.isLt⟩, Fin.cons true v⟩))) =
          (fun j v => projR z (nonMonEasyIdxEquiv m (Sum.inr ⟨j, v⟩))) := by
            funext j v; simp [projR]
      change (if z (nonMonEasyIdxEquiv (m + 1) (Sum.inl 0)) = false then
          z (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩)) ||
            nonMonEasyEval m (fun i => z (nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ)))
              (fun j v => z (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨j.val + 1,
                Nat.succ_lt_succ j.isLt⟩, Fin.cons false v⟩)))
        else z (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩)) &&
          nonMonEasyEval m (fun i => z (nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ)))
            (fun j v => z (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨j.val + 1,
              Nat.succ_lt_succ j.isLt⟩, Fin.cons true v⟩)))) = _
      split_ifs
      · rw [hL, hLy]; rfl
      · rw [hR, hRy]; rfl
    have hprojL_res : ∀ z ∈ resolutions (mkNme s y), projL z ∈ resolutions (mkNme sT (yB false)) :=
      fun z hz =>
      mem_resolutions_iff.mpr fun k b hk => by
        cases hsym : (nonMonEasyIdxEquiv m).symm k with
        | inl i =>
          simp only [mkNme, hsym] at hk
          simpa [projL, hsym] using mem_resolutions_iff.mp hz (nonMonEasyIdxEquiv (m +
            1) (Sum.inl i.succ)) b (by simp [mkNme, sT, hk])
        | inr p =>
          simp only [mkNme, hsym] at hk
          simpa [projL, hsym] using mem_resolutions_iff.mp hz
            (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨p.1.val +
              1, Nat.succ_lt_succ p.1.isLt⟩, Fin.cons false p.2⟩))
            b (by simp [mkNme, yB, hk])
    have hprojR_res : ∀ z ∈ resolutions (mkNme s y), projR z ∈ resolutions (mkNme sT (yB true)) :=
      fun z hz =>
      mem_resolutions_iff.mpr fun k b hk => by
        cases hsym : (nonMonEasyIdxEquiv m).symm k with
        | inl i =>
          simp only [mkNme, hsym] at hk
          simpa [projR, hsym] using mem_resolutions_iff.mp hz (nonMonEasyIdxEquiv (m +
            1) (Sum.inl i.succ)) b (by simp [mkNme, sT, hk])
        | inr p =>
          simp only [mkNme, hsym] at hk
          simpa [projR, hsym] using mem_resolutions_iff.mp hz
            (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨p.1.val +
              1, Nat.succ_lt_succ p.1.isLt⟩, Fin.cons true p.2⟩))
            b (by simp [mkNme, yB, hk])
    -- Conversely, given `(b0, br, z0)` with `z0 ∈ Res(mkNme sT (yB b0))`, we can lift to a
    -- resolution of `mkNme s y`!
    have hlift : ∀ (b0 br : Bool) (z0 : Cslib.BitString (m + (2 ^ (m + 1) - 1))),
        (∀ c, s 0 = .ofBool c → b0 = c) →
        (∀ c, root = .ofBool c → br = c) →
        z0 ∈ resolutions (mkNme sT (yB b0)) →
        ∃ z ∈ resolutions (mkNme s y),
          z (nonMonEasyIdxEquiv (m + 1) (Sum.inl 0)) = b0 ∧
          z (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩)) = br ∧
          (if b0 = false then projL z else projR z) = z0 := by
      intro b0 br z0 hb0 hbr hz0
      let z : Cslib.BitString (m + 1 + (2 ^ (m + 2) - 1)) := fun k =>
        match (nonMonEasyIdxEquiv (m + 1)).symm k with
        | Sum.inl i =>
          if hi : i = 0 then b0
          else z0 (nonMonEasyIdxEquiv m (Sum.inl ⟨i.val - 1, by omega⟩))
        | Sum.inr ⟨j, v⟩ =>
          if hj : j.val = 0 then br
          else if v ⟨0, by omega⟩ = b0 then
            z0 (nonMonEasyIdxEquiv m (Sum.inr ⟨⟨j.val - 1, by omega⟩,
              fun i => v ⟨i.val + 1, by have hi := i.isLt; dsimp at hi; omega⟩⟩))
          else (y j v).toOption.getD false
      refine ⟨z, mem_resolutions_iff.mpr fun k c hk => ?_, by simp [z], by simp [z], ?_⟩
      · cases hsym : (nonMonEasyIdxEquiv (m + 1)).symm k with
        | inl i =>
          simp only [mkNme, hsym] at hk
          cases i using Fin.cases with
          | zero => simp only [z, hsym, ↓reduceDIte]; exact hb0 c hk
          | succ i' =>
            simp only [z, hsym, Fin.succ_ne_zero, ↓reduceDIte]
            exact mem_resolutions_iff.mp hz0 (nonMonEasyIdxEquiv m (Sum.inl i')) c (by simp [mkNme,
              sT, hk])
        | inr p =>
          rcases p with ⟨j, v⟩
          simp only [mkNme, hsym] at hk
          by_cases hj : j.val = 0
          · simp only [z, hsym, hj, ↓reduceDIte]
            have hjp : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj
            subst hjp
            have hv0 : v = Fin.elim0 := Subsingleton.elim _ _
            subst hv0; exact hbr c hk
          · simp only [z, hsym, hj, ↓reduceDIte]
            split_ifs with hvb
            · refine mem_resolutions_iff.mp hz0 _ c ?_
              simp only [mkNme, Equiv.symm_apply_apply, yB]
              have hyEq : ∀ (k' : Fin (m + 2)) (hk' : k'.val = j.val) (u' : Fin k'.val → Bool),
                  (∀ i : Fin k'.val, u' i = v ⟨i.val, hk' ▸ i.isLt⟩) → y k' u' = y j v := by
                rintro k' hk' u' hu'
                have he : k' = j := Fin.ext hk'
                subst he
                exact congrArg (y k') (funext hu')
              have hval := hyEq ⟨j.val - 1 + 1, Nat.succ_lt_succ (by have := j.isLt; omega)⟩
                (by dsimp; omega)
                (Fin.cons (α := fun _ => Bool) b0 fun i : Fin (j.val - 1) =>
                  v ⟨i.val + 1, by have hi := i.isLt; omega⟩)
                (fun i => by
                  cases i using Fin.cases with
                  | zero => exact hvb.symm
                  | succ r => rfl)
              exact hval.trans hk
            · cases c <;> simp [hk]
      · cases b0
        · simp only [↓reduceIte]; funext k
          cases hsym : (nonMonEasyIdxEquiv m).symm k with
          | inl i =>
            simp only [projL, z, hsym, Equiv.symm_apply_apply, Fin.succ_ne_zero, ↓reduceDIte]
            have hi' : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin m) = i :=
              Fin.ext (by simp)
            rw [hi', ← hsym, Equiv.apply_symm_apply]
          | inr p =>
            rcases p with ⟨j, v⟩
            have hc0 : Fin.cons (α := fun _ => Bool) false v ⟨0, Nat.zero_lt_succ _⟩ = false := rfl
            simp only [projL, z, hsym, Equiv.symm_apply_apply, Nat.add_eq_zero_iff,
              Nat.one_ne_zero, and_false, ↓reduceDIte, hc0, ↓reduceIte]
            have hsig : (⟨⟨j.val + 1 - 1, by have := j.isLt; omega⟩,
                fun i : Fin (j.val + 1 - 1) =>
                  Fin.cons (α := fun _ => Bool) false v ⟨i.val + 1, by have := i.isLt; omega⟩⟩ :
                Σ r : Fin (m + 1), (Fin r.val → Bool)) = ⟨j, v⟩ := by
              have hje : (⟨j.val + 1 - 1, by have := j.isLt; omega⟩ : Fin (m + 1)) = j :=
                Fin.ext (by simp)
              refine Sigma.ext hje ?_
              have hcast : ∀ (r : Fin (m + 1)) (hr : r = j),
                  (fun i : Fin r.val => Fin.cons (α := fun _ => Bool) false v
                    ⟨i.val + 1, by have := i.isLt; subst hr; exact Nat.succ_lt_succ this⟩) ≍ v := by
                rintro _ rfl; exact heq_of_eq (funext fun _ => rfl)
              exact hcast _ hje
            rw [hsig, ← hsym, Equiv.apply_symm_apply]
        · simp only [Bool.true_eq_false, ↓reduceIte]; funext k
          cases hsym : (nonMonEasyIdxEquiv m).symm k with
          | inl i =>
            simp only [projR, z, hsym, Equiv.symm_apply_apply, Fin.succ_ne_zero, ↓reduceDIte]
            have hi' : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin m) = i :=
              Fin.ext (by simp)
            rw [hi', ← hsym, Equiv.apply_symm_apply]
          | inr p =>
            rcases p with ⟨j, v⟩
            have hc0 : Fin.cons (α := fun _ => Bool) true v ⟨0, Nat.zero_lt_succ _⟩ = true := rfl
            simp only [projR, z, hsym, Equiv.symm_apply_apply, Nat.add_eq_zero_iff,
              Nat.one_ne_zero, and_false, ↓reduceDIte, hc0, ↓reduceIte]
            have hsig : (⟨⟨j.val + 1 - 1, by have := j.isLt; omega⟩,
                fun i : Fin (j.val + 1 - 1) =>
                  Fin.cons (α := fun _ => Bool) true v ⟨i.val + 1, by have := i.isLt; omega⟩⟩ :
                Σ r : Fin (m + 1), (Fin r.val → Bool)) = ⟨j, v⟩ := by
              have hje : (⟨j.val + 1 - 1, by have := j.isLt; omega⟩ : Fin (m + 1)) = j :=
                Fin.ext (by simp)
              refine Sigma.ext hje ?_
              have hcast : ∀ (r : Fin (m + 1)) (hr : r = j),
                  (fun i : Fin r.val => Fin.cons (α := fun _ => Bool) true v
                    ⟨i.val + 1, by have := i.isLt; subst hr; exact Nat.succ_lt_succ this⟩) ≍ v := by
                rintro _ rfl; exact heq_of_eq (funext fun _ => rfl)
              exact hcast _ hje
            rw [hsig, ← hsym, Equiv.apply_symm_apply]
    -- Use `HasVal v d` (`v = .ofBool d ∨ v = .unknown`) to unify all 81 cases cleanly.
    let HasVal (v : K3) (d : Bool) : Prop := v = .ofBool d ∨ v = .unknown
    have hHasVal_res : ∀ {k : ℕ} (g : Cslib.BooleanFunction k) (u : K3String k) (d : Bool),
        HasVal (hazardFreeExt g u) d ↔ ∃ w ∈ resolutions u, g w = d := fun g u d => by
      cases h : hazardFreeExt g u with
      | unknown =>
        obtain ⟨⟨w0, hw0, h0⟩, ⟨w1, hw1, h1⟩⟩ := (hazardFreeExt_eq_unknown_iff g u).mp h
        cases d
        · exact ⟨fun _ => ⟨w0, hw0, h0⟩, fun _ => Or.inr rfl⟩
        · exact ⟨fun _ => ⟨w1, hw1, h1⟩, fun _ => Or.inr rfl⟩
      | false =>
        have hf := (hazardFreeExt_eq_false_iff g u).mp h
        obtain ⟨w0, hw0⟩ := resolutions_nonempty u
        cases d
        · exact ⟨fun _ => ⟨w0, hw0, hf w0 hw0⟩, fun _ => Or.inl rfl⟩
        · exact ⟨(fun hh => by rcases hh with h1 | h1 <;> cases h1),
            fun ⟨w, hw, hg⟩ => by rw [hf w hw] at hg; cases hg⟩
      | true =>
        have ht := (hazardFreeExt_eq_true_iff g u).mp h
        obtain ⟨w0, hw0⟩ := resolutions_nonempty u
        cases d
        · exact ⟨(fun hh => by rcases hh with h1 | h1 <;> cases h1),
            fun ⟨w, hw, hg⟩ => by rw [ht w hw] at hg; cases hg⟩
        · exact ⟨fun _ => ⟨w0, hw0, ht w0 hw0⟩, fun _ => Or.inl rfl⟩
    have hHasVal_eq : ∀ d : Bool,
        HasVal (hazardFreeExt (nonMonEasyFun (m + 1)) (mkNme s y)) d ↔
          HasVal (match s 0 with
            | .false => root ⊔ r0
            | .true => root ⊓ r1
            | .unknown => if root ⊔ r0 = root ⊓ r1 then root ⊔ r0 else .unknown) d := by
      intro d
      rw [hHasVal_res]
      have hres_iff : (∃ z ∈ resolutions (mkNme s y), nonMonEasyFun (m + 1) z = d) ↔
          (HasVal (s 0) false ∧ ∃ br, HasVal root br ∧ ∃ v, HasVal r0 v ∧ (br || v) = d) ∨
          (HasVal (s 0) true ∧ ∃ br, HasVal root br ∧ ∃ v, HasVal r1 v ∧ (br && v) = d) := by
        constructor
        · rintro ⟨z, hz, hfz⟩
          rw [hproj_eval] at hfz
          have hzs0 : HasVal (s 0) (z (nonMonEasyIdxEquiv (m + 1) (Sum.inl 0))) := by
            cases hs0 : s 0 with
            | unknown => exact Or.inr rfl
            | false =>
              have := mem_resolutions_iff.mp hz (nonMonEasyIdxEquiv (m +
                1) (Sum.inl 0)) false (by simp [mkNme, hs0])
              exact Or.inl (by simp [this])
            | true =>
              have := mem_resolutions_iff.mp hz (nonMonEasyIdxEquiv (m +
                1) (Sum.inl 0)) true (by simp [mkNme, hs0])
              exact Or.inl (by simp [this])
          have hzroot : HasVal root (z (nonMonEasyIdxEquiv (m +
            1) (Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩))) := by
            cases hr : root with
            | unknown => exact Or.inr rfl
            | false =>
              have hval := mem_resolutions_iff.mp hz
                (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩))
                false (by simp only [mkNme, Equiv.symm_apply_apply]; exact hr)
              exact Or.inl (by rw [hval]; rfl)
            | true =>
              have hval := mem_resolutions_iff.mp hz
                (nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩))
                true (by simp only [mkNme, Equiv.symm_apply_apply]; exact hr)
              exact Or.inl (by rw [hval]; rfl)
          cases hb0 : z (nonMonEasyIdxEquiv (m + 1) (Sum.inl 0)) with
          | false =>
            rw [hb0] at hzs0; simp only [hb0, ↓reduceIte] at hfz
            exact Or.inl ⟨hzs0, _, hzroot, nonMonEasyFun m (projL z),
              (hHasVal_res _ _ _).mpr ⟨projL z, hprojL_res z hz, rfl⟩, hfz⟩
          | true =>
            rw [hb0] at hzs0; simp only [hb0, Bool.true_eq_false, ↓reduceIte] at hfz
            exact Or.inr ⟨hzs0, _, hzroot, nonMonEasyFun m (projR z),
              (hHasVal_res _ _ _).mpr ⟨projR z, hprojR_res z hz, rfl⟩, hfz⟩
        · rintro (⟨hs0, br, hbr, v, hv, hbv⟩ | ⟨hs0, br, hbr, v, hv, hbv⟩)
          · obtain ⟨z0, hz0, hfz0⟩ := (hHasVal_res _ _ v).mp hv
            have hb0' : ∀ c, s 0 = .ofBool c → false = c := fun c hc => by
              rcases hs0 with h | h <;> rw [h] at hc
              · exact Cslib.Logic.Kleene.Value.ofBool_inj.mp hc
              · exact absurd hc (Cslib.Logic.Kleene.Value.unknown_ne_ofBool c)
            have hbr' : ∀ c, root = .ofBool c → br = c := fun c hc => by
              rcases hbr with h | h <;> rw [h] at hc
              · exact Cslib.Logic.Kleene.Value.ofBool_inj.mp hc
              · exact absurd hc (Cslib.Logic.Kleene.Value.unknown_ne_ofBool c)
            obtain ⟨z, hz, hzs0, hzroot, hzp⟩ := hlift false br z0 hb0' hbr' hz0
            refine ⟨z, hz, ?_⟩
            simp only [↓reduceIte] at hzp
            rw [hproj_eval, hzs0, hzroot, hzp, hfz0]; simpa using hbv
          · obtain ⟨z0, hz0, hfz0⟩ := (hHasVal_res _ _ v).mp hv
            have hb0' : ∀ c, s 0 = .ofBool c → true = c := fun c hc => by
              rcases hs0 with h | h <;> rw [h] at hc
              · exact Cslib.Logic.Kleene.Value.ofBool_inj.mp hc
              · exact absurd hc (Cslib.Logic.Kleene.Value.unknown_ne_ofBool c)
            have hbr' : ∀ c, root = .ofBool c → br = c := fun c hc => by
              rcases hbr with h | h <;> rw [h] at hc
              · exact Cslib.Logic.Kleene.Value.ofBool_inj.mp hc
              · exact absurd hc (Cslib.Logic.Kleene.Value.unknown_ne_ofBool c)
            obtain ⟨z, hz, hzs0, hzroot, hzp⟩ := hlift true br z0 hb0' hbr' hz0
            refine ⟨z, hz, ?_⟩
            simp only [Bool.true_eq_false, ↓reduceIte] at hzp
            rw [hproj_eval, hzs0, hzroot, hzp, hfz0]; simpa using hbv
      rw [hres_iff]
      cases s 0 <;> cases root <;> cases r0 <;> cases r1 <;> cases d <;> simp [HasVal]
    -- Two `K3` values with identical `HasVal` sets are equal!
    have h0 := hHasVal_eq false
    have h1 := hHasVal_eq true
    cases hL : hazardFreeExt (nonMonEasyFun (m + 1)) (mkNme s y) <;>
      cases hR : (match s 0 with
        | .false => root ⊔ r0
        | .true => root ⊓ r1
        | .unknown => if root ⊔ r0 = root ⊓ r1 then root ⊔ r0 else .unknown) <;>
      first | exact hR.symm | (exfalso; simp [HasVal, hL, hR] at h0 h1)

/-- Figure 1's 9-case hazard-free ternary decision tree of depth `2n + 1` for `nonMonEasyFun n`. -/
private noncomputable def nmeTree : (n : ℕ) → TernaryTree (Fin (n + (2 ^ (n + 1) - 1))) K3
  | 0 =>
    .node (nonMonEasyIdxEquiv 0 (Sum.inr ⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0⟩))
      (.leaf .false) (.leaf .unknown) (.leaf .true)
  | m + 1 =>
    let embL : Fin (m + (2 ^ (m + 1) - 1)) → Fin (m + 1 + (2 ^ (m + 2) - 1)) := fun k =>
      match (nonMonEasyIdxEquiv m).symm k with
      | Sum.inl i => nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ)
      | Sum.inr ⟨j, v⟩ => nonMonEasyIdxEquiv (m + 1)
          (Sum.inr ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, Fin.cons false v⟩)
    let embR : Fin (m + (2 ^ (m + 1) - 1)) → Fin (m + 1 + (2 ^ (m + 2) - 1)) := fun k =>
      match (nonMonEasyIdxEquiv m).symm k with
      | Sum.inl i => nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ)
      | Sum.inr ⟨j, v⟩ => nonMonEasyIdxEquiv (m + 1)
          (Sum.inr ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, Fin.cons true v⟩)
    let TL := (nmeTree m).mapQueries embL
    let TR := (nmeTree m).mapQueries embR
    let T0' := TL.map fun v => if v = .false then .false else .unknown
    let T0'' := TL.map fun v => if v = .true then .true else .unknown
    let T1' := TR.map fun v => if v = .false then .false else .unknown
    let T1'' := TR.map fun v => if v = .true then .true else .unknown
    let s0 := nonMonEasyIdxEquiv (m + 1) (Sum.inl 0)
    let y0 := nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩)
    .node s0
      (.node y0 TL T0'' (.leaf .true))
      (.node y0 T0' (.leaf .unknown) T1'')
      (.node y0 (.leaf .false) T1' TR)

private theorem depth_nmeTree (n : ℕ) : (nmeTree n).depth = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [nmeTree, TernaryTree.depth_node, TernaryTree.depth_leaf, TernaryTree.depth_map,
      TernaryTree.depth_mapQueries, ih]
    omega

private theorem eval_nmeTree (n : ℕ) (x : K3String (n + (2 ^ (n + 1) - 1))) :
    (nmeTree n).eval x = hazardFreeExt (nonMonEasyFun n) x := by
  -- Rewrite `x = mkNme (nmeSel x) (nmeData x)` and induct on `n`.
  have hmk : ∀ (m : ℕ) (z : K3String (m + (2 ^ (m + 1) - 1))), z =
    mkNme (nmeSel z) (nmeData z) := by
    intro m z; funext k
    have heq := (Equiv.apply_symm_apply (nonMonEasyIdxEquiv m) k).symm
    conv_lhs => rw [heq]
    cases h : (nonMonEasyIdxEquiv m).symm k with
    | inl i => simp [mkNme, nmeSel, h]
    | inr p => simp [mkNme, nmeData, h]
  induction n with
  | zero =>
    rw [hmk 0 x, hazardFreeExt_nonMonEasy 0]
    simp only [nmeTree, TernaryTree.eval_leaf, TernaryTree.eval_node, nmeData, mkNme,
      Equiv.symm_apply_apply]
    cases x (nonMonEasyIdxEquiv 0 (Sum.inr ⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0⟩)) <;> rfl
  | succ m ih =>
    conv_rhs => rw [hmk (m + 1) x, hazardFreeExt_nonMonEasy (m + 1)]
    simp only [nmeTree, TernaryTree.eval_leaf, TernaryTree.eval_node, TernaryTree.eval_map,
      TernaryTree.eval_mapQueries]
    have hL : (x ∘ fun k => match (nonMonEasyIdxEquiv m).symm k with
        | Sum.inl i => nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ)
        | Sum.inr ⟨j, v⟩ => nonMonEasyIdxEquiv (m + 1)
            (Sum.inr ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, Fin.cons false v⟩)) =
        mkNme (fun i => nmeSel x i.succ)
          (fun j v => nmeData x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.cons false v)) := by
      funext k; cases h : (nonMonEasyIdxEquiv m).symm k <;> simp [mkNme, nmeSel, nmeData, h]
    have hR : (x ∘ fun k => match (nonMonEasyIdxEquiv m).symm k with
        | Sum.inl i => nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ)
        | Sum.inr ⟨j, v⟩ => nonMonEasyIdxEquiv (m + 1)
            (Sum.inr ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, Fin.cons true v⟩)) =
        mkNme (fun i => nmeSel x i.succ)
          (fun j v => nmeData x ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.cons true v)) := by
      funext k; cases h : (nonMonEasyIdxEquiv m).symm k <;> simp [mkNme, nmeSel, nmeData, h]
    rw [ih, ih, hL, hR]
    change (match x (nonMonEasyIdxEquiv (m + 1) (Sum.inl 0)) with
      | .false => _ | .unknown => _ | .true => _) = _
    simp only [nmeSel, nmeData]
    have hstep : ∀ a b c d : K3,
        (match a with
        | .false =>
          match b with
          | .false => c
          | .unknown => if c = .true then .true else .unknown
          | .true => .true
        | .unknown =>
          match b with
          | .false => if c = .false then .false else .unknown
          | .unknown => .unknown
          | .true => if d = .true then .true else .unknown
        | .true =>
          match b with
          | .false => .false
          | .unknown => if d = .false then .false else .unknown
          | .true => d) =
        (match a with
        | .false => b ⊔ c
        | .true => b ⊓ d
        | .unknown => if b ⊔ c = b ⊓ d then b ⊔ c else .unknown) := by
      intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    exact hstep _ _ _ _

/-- **Theorem 4.7 (Part 3, `app:nonmoneasy`) of `arXiv:2507.00148`**:
`D_u(f_n) = 2n + 1` for every `n ≥ 1` (in fact for all `n : ℕ`). -/
theorem nonMonEasyFun_uDepth_eq (n : ℕ) :
    TernaryTree.uDepth (nonMonEasyFun n) = 2 * n + 1 := by
  refine le_antisymm ?_ ?_
  · exact (TernaryTree.uDepth_le_depth (eval_nmeTree n)).trans_eq (depth_nmeTree n)
  · -- Lower bound: `s_u(f_n, x) ≥ 2n + 1` at `s = 0^n`, `y_{0^j} = 0` (`j < n`), `y_{0^n} = u`,
    -- and all other `y_v = 0`! Every `u`-sensitive coordinate must be queried by any tree.
    have hsu : ∀ m : ℕ,
        let x0 : K3String (m + (2 ^ (m + 1) - 1)) :=
          mkNme (fun _ => .false)
            (fun j v => if j.val = m ∧ ∀ r, v r = false then .unknown else .false)
        hazardFreeExt (nonMonEasyFun m) x0 = .unknown ∧
          2 * m + 1 ≤ uSensitivityAt (nonMonEasyFun m) x0 := by
      intro m
      induction m with
      | zero =>
        dsimp only
        have hval : hazardFreeExt (nonMonEasyFun 0)
            (mkNme (fun _ => .false) (fun j v => if j.val = 0 ∧
              ∀ r, v r = false then .unknown else .false)) = .unknown := by
          rw [hazardFreeExt_nonMonEasy 0]; simp
        refine ⟨hval, ?_⟩
        have hmem : nonMonEasyIdxEquiv 0 (Sum.inr ⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0⟩) ∈
            uSensitiveCoords (nonMonEasyFun 0)
              (mkNme (fun _ => .false) (fun j v => if j.val = 0 ∧
                ∀ r, v r = false then .unknown else .false)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .false, ?_⟩
          rw [hval]
          have hupd : Function.update (mkNme (fun _ => .false)
              (fun j v => if j.val = 0 ∧ ∀ r, v r = false then .unknown else .false))
              (nonMonEasyIdxEquiv 0 (Sum.inr ⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0⟩)) .false =
              mkNme (fun _ => .false) (fun _ _ => .false) := by
            funext k
            cases h : (nonMonEasyIdxEquiv 0).symm k with
            | inl i => exact i.elim0
            | inr p =>
              rcases p with ⟨pj, pv⟩
              have hp : (⟨pj, pv⟩ : Σ j : Fin 1, Fin j.val → Bool) =
                  ⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0⟩ := by
                have hpj : pj = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
                subst hpj; exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
              have hk : k = nonMonEasyIdxEquiv 0 (Sum.inr ⟨⟨0, Nat.zero_lt_one⟩, Fin.elim0⟩) := by
                rw [← hp, ← h, Equiv.apply_symm_apply]
              simp [hk, mkNme]
          rw [hupd, hazardFreeExt_nonMonEasy 0]; decide
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      | succ m ih =>
        obtain ⟨ih_val, ih_card⟩ := ih
        dsimp only at ih_val ih_card ⊢
        set s0 : K3String (m + 1) := fun _ => .false
        set y0 : (j : Fin (m + 2)) → (Fin j.val → Bool) → K3 :=
          fun j v => if j.val = m + 1 ∧ ∀ r, v r = false then .unknown else .false
        set x0 := mkNme s0 y0
        have hbr0 : (fun (j : Fin (m + 1)) (v : Fin j.val → Bool) =>
            y0 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Fin.cons false v)) =
            fun j v => if j.val = m ∧ ∀ r, v r = false then .unknown else .false := by
          funext j v
          have hiff : (∀ r : Fin (j.val + 1), Fin.cons (α := fun _ => Bool) false v r = false) ↔
              ∀ r : Fin j.val, v r = false :=
            ⟨fun h r => h r.succ, fun h r => Fin.cases rfl h r⟩
          simp [y0, hiff]
        have hval : hazardFreeExt (nonMonEasyFun (m + 1)) x0 = .unknown := by
          rw [hazardFreeExt_nonMonEasy (m + 1)]
          simp only [s0, y0, Nat.zero_ne_add_one, false_and, ↓reduceIte, hbr0, ih_val]
          rfl
        refine ⟨hval, ?_⟩
        -- Show `uSensitiveCoords` contains:
        -- (1) `s_0` (flip to `.true` gives `.false ⊓ ... = .false ≠ .unknown`),
        -- (2) `y_{()}` (flip to `.true` gives `.true ⊔ ... = .true ≠ .unknown`),
        -- (3) the image of all `2m + 1` sensitive coords of `x0_m` under `embL`!
        let embL : Fin (m + (2 ^ (m + 1) - 1)) ↪ Fin (m + 1 + (2 ^ (m + 2) - 1)) :=
          ⟨fun k => match (nonMonEasyIdxEquiv m).symm k with
            | Sum.inl i => nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ)
            | Sum.inr ⟨j, v⟩ => nonMonEasyIdxEquiv (m + 1)
                (Sum.inr ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, Fin.cons false v⟩),
            fun k1 k2 heq => by
              cases h1 : (nonMonEasyIdxEquiv m).symm k1 <;>
                cases h2 : (nonMonEasyIdxEquiv m).symm k2 <;>
                simp only [h1, h2] at heq
              · have := Fin.succ_injective _ (Sum.inl.inj ((nonMonEasyIdxEquiv (m +
                1)).injective heq))
                exact (nonMonEasyIdxEquiv m).symm.injective (h1.trans (this ▸ h2.symm))
              · exact absurd ((nonMonEasyIdxEquiv (m + 1)).injective heq) (by simp)
              · exact absurd ((nonMonEasyIdxEquiv (m + 1)).injective heq) (by simp)
              · have hs := Sum.inr.inj ((nonMonEasyIdxEquiv (m + 1)).injective heq)
                cases ‹Sigma _› with | mk j1 v1 => cases ‹Sigma _› with | mk j2 v2 =>
                  have hj : j1 = j2 := Fin.ext (by
                    have := congrArg (fun p : Σ j : Fin (m + 2), (Fin j.val → Bool) => p.1.val) hs
                    dsimp at this; omega)
                  subst hj
                  have hv : v1 = v2 := by
                    have hcon := eq_of_heq (Sigma.ext_iff.mp hs).2
                    funext r
                    have := congrFun hcon r.succ
                    simpa using this.symm
                  subst hv
                  exact (nonMonEasyIdxEquiv m).symm.injective (h1.trans h2.symm)⟩
        let iS0 := nonMonEasyIdxEquiv (m + 1) (Sum.inl 0)
        let iY0 := nonMonEasyIdxEquiv (m + 1) (Sum.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩)
        have hS0 : iS0 ∈ uSensitiveCoords (nonMonEasyFun (m + 1)) x0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .true, ?_⟩
          rw [hval]
          have hupd : Function.update x0 iS0 .true = mkNme (Function.update s0 0 .true) y0 := by
            funext k; by_cases hk : k = iS0
            · subst hk; simp [x0, iS0, mkNme]
            · simp only [Function.update_of_ne hk, x0, mkNme]
              cases h : (nonMonEasyIdxEquiv (m + 1)).symm k with
              | inr _ => rfl
              | inl i =>
                have hi0 : i ≠ 0 :=
                  fun h0 => hk (by rw [← Equiv.apply_symm_apply (nonMonEasyIdxEquiv (m +
                    1)) k, h, h0])
                simp [hi0]
          rw [hupd, hazardFreeExt_nonMonEasy (m + 1)]
          simp [y0]
        have hY0 : iY0 ∈ uSensitiveCoords (nonMonEasyFun (m + 1)) x0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .true, ?_⟩
          rw [hval]
          have hupd : Function.update x0 iY0 .true =
              mkNme s0 (fun j v => if j.val = 0 then .true else y0 j v) := by
            funext k; by_cases hk : k = iY0
            · subst hk; simp [x0, iY0, mkNme]
            · simp only [Function.update_of_ne hk, x0, mkNme]
              cases h : (nonMonEasyIdxEquiv (m + 1)).symm k with
              | inl _ => rfl
              | inr p =>
                have hp0 : p.1.val ≠ 0 := fun h0 => hk (by
                  rcases p with ⟨pj, pv⟩
                  have hp : (⟨pj, pv⟩ : Σ j : Fin (m + 2), (Fin j.val → Bool)) =
                      ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩ := by
                    have hje : pj = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
                    subst hje
                    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
                  rw [← Equiv.apply_symm_apply (nonMonEasyIdxEquiv (m + 1)) k, h, hp])
                simp [hp0]
          rw [hupd, hazardFreeExt_nonMonEasy (m + 1)]
          simp [s0]
        have hembL : ∀ k, embL k = match (nonMonEasyIdxEquiv m).symm k with
            | Sum.inl i => nonMonEasyIdxEquiv (m + 1) (Sum.inl i.succ)
            | Sum.inr ⟨j, v⟩ => nonMonEasyIdxEquiv (m + 1)
                (Sum.inr ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, Fin.cons false v⟩) := fun _ => rfl
        have hImg : (uSensitiveCoords (nonMonEasyFun m)
              (mkNme (fun _ => .false)
                (fun j v => if j.val = m ∧ ∀ r, v r = false then .unknown else .false))).map embL ⊆
            uSensitiveCoords (nonMonEasyFun (m + 1)) x0 := by
          intro k hk
          obtain ⟨k', hk', rfl⟩ := Finset.mem_map.mp hk
          obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hk').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, ?_⟩
          rw [hval]
          have hupd_eq : Function.update x0 (embL k') v =
              mkNme (Fin.cases .false (fun r =>
                  if nonMonEasyIdxEquiv m (Sum.inl r) = k' then v else .false))
              (fun j u =>
                if hj : j.val = 0 then .false
                else if u ⟨0, by omega⟩ = false then
                  Function.update (mkNme (fun _ => .false)
                    (fun j' v' => if j'.val = m ∧ ∀ r, v' r = false then .unknown else .false)) k' v
                    (nonMonEasyIdxEquiv m (Sum.inr ⟨⟨j.val - 1, by omega⟩, fun r => u ⟨r.val +
                      1, by have hr := r.isLt; dsimp at hr; omega⟩⟩))
                else .false) := by
            funext q
            by_cases hq : q = embL k'
            · subst hq
              cases hsym : (nonMonEasyIdxEquiv m).symm k' with
              | inl i =>
                have hk'e : k' = nonMonEasyIdxEquiv m (Sum.inl i) := by
                  rw [← hsym, Equiv.apply_symm_apply]
                simp [hembL, mkNme, hk'e]
              | inr p =>
                rcases p with ⟨pj, pv⟩
                have hk'e : k' = nonMonEasyIdxEquiv m (Sum.inr ⟨pj, pv⟩) := by
                  rw [← hsym, Equiv.apply_symm_apply]
                have hc0 : Fin.cons (α := fun _ => Bool) false pv ⟨0, Nat.zero_lt_succ _⟩ =
                    false := rfl
                simp only [Function.update_self, hembL, hsym, mkNme, Equiv.symm_apply_apply,
                  Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte, hc0, ↓reduceIte]
                have heq : nonMonEasyIdxEquiv m (Sum.inr ⟨⟨pj.val + 1 - 1, by
                      have := pj.isLt; omega⟩,
                    fun r : Fin (pj.val + 1 - 1) =>
                      (Fin.cons (α := fun _ => Bool) false pv)
                        ⟨r.val + 1, by have := r.isLt; omega⟩⟩) = k' := by
                  rw [hk'e]
                  refine congrArg (fun p => nonMonEasyIdxEquiv m (Sum.inr p)) ?_
                  have hje : (⟨pj.val + 1 - 1, by have := pj.isLt; omega⟩ : Fin (m + 1)) = pj :=
                    Fin.ext (by simp)
                  refine Sigma.ext hje ?_
                  have hcast : ∀ (r : Fin (m + 1)) (hr : r = pj),
                      (fun i : Fin r.val => Fin.cons (α := fun _ => Bool) false pv
                        ⟨i.val + 1, by have := i.isLt; subst hr; exact Nat.succ_lt_succ this⟩) ≍
                        pv := by
                    rintro _ rfl; exact heq_of_eq (funext fun _ => rfl)
                  exact hcast _ hje
                rw [heq, Function.update_self]
            · rw [Function.update_of_ne hq]
              cases hsym : (nonMonEasyIdxEquiv (m + 1)).symm q with
              | inl i =>
                cases i using Fin.cases with
                | zero => simp [x0, s0, mkNme, hsym]
                | succ r =>
                  have hne : nonMonEasyIdxEquiv m (Sum.inl r) ≠ k' := fun h => hq (by
                    have h1 := congrArg (nonMonEasyIdxEquiv m).symm h
                    simp only [Equiv.symm_apply_apply] at h1
                    rw [← Equiv.apply_symm_apply (nonMonEasyIdxEquiv (m + 1)) q, hsym]
                    simp [hembL, ← h1])
                  simp [x0, s0, mkNme, hsym, hne]
              | inr p =>
                rcases p with ⟨j, u⟩
                by_cases hj : j.val = 0
                · simp [x0, y0, mkNme, hsym, hj]
                · simp only [x0, mkNme, hsym, hj, ↓reduceDIte]
                  by_cases hu0 : u ⟨0, by omega⟩ = false
                  · simp only [hu0, ↓reduceIte]
                    have hne : nonMonEasyIdxEquiv m (Sum.inr ⟨⟨j.val - 1, by have := j.isLt; omega⟩,
                        fun r : Fin (j.val - 1) => u ⟨r.val + 1, by have := r.isLt; omega⟩⟩) ≠
                        k' := fun h => by
                      apply hq
                      have hsym' := congrArg (nonMonEasyIdxEquiv m).symm h
                      simp only [Equiv.symm_apply_apply] at hsym'
                      rw [← Equiv.apply_symm_apply (nonMonEasyIdxEquiv (m + 1)) q, hsym, hembL,
                        ← hsym']
                      refine congrArg (fun p => nonMonEasyIdxEquiv (m + 1) (Sum.inr p)) ?_
                      have hje : (⟨j.val - 1 + 1, Nat.succ_lt_succ (by have := j.isLt; omega)⟩ :
                          Fin (m + 2)) = j := Fin.ext (by dsimp; omega)
                      symm
                      refine Sigma.ext hje ?_
                      have hcast : ∀ (r : Fin (m + 2)) (hr : r = j)
                          (w : Fin r.val → Bool),
                          (∀ i : Fin r.val, w i = u ⟨i.val, by subst hr; exact i.isLt⟩) →
                          w ≍ u := by
                        rintro _ rfl w hw; exact heq_of_eq (funext hw)
                      exact hcast _ hje
                        (Fin.cons (α := fun _ => Bool) false fun r =>
                          u ⟨r.val + 1, by have := r.isLt; omega⟩) fun i => by
                        cases i using Fin.cases with
                        | zero => exact hu0.symm
                        | succ r' => rfl
                    rw [Function.update_of_ne hne]
                    simp only [mkNme, Equiv.symm_apply_apply]
                    have hiff : (j.val = m + 1 ∧ ∀ r : Fin j.val, u r = false) ↔
                        (j.val - 1 = m ∧ ∀ r : Fin (j.val - 1),
                          u ⟨r.val + 1, by have := r.isLt; omega⟩ = false) := by
                      constructor
                      · rintro ⟨h1, h2⟩; exact ⟨by omega, fun r => h2 _⟩
                      · rintro ⟨h1, h2⟩; refine ⟨by omega, fun r => ?_⟩
                        by_cases hr0 : r.val = 0
                        · have : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [this, hu0]
                        · have := h2 ⟨r.val - 1, by omega⟩
                          have heq : (⟨r.val - 1 + 1, by omega⟩ : Fin j.val) = r :=
                            Fin.ext (by dsimp; omega)
                          rwa [heq] at this
                    simp [y0, hiff]
                  · simp only [hu0]
                    have hnot : ¬ (j.val = m + 1 ∧ ∀ r, u r = false) := fun h => hu0 (h.2 _)
                    simp [y0, hnot]
          rw [hupd_eq, hazardFreeExt_nonMonEasy (m + 1)]
          -- The `s 0 = .false`, `y ⟨0⟩ = .false` branch reduces to `hazardFreeExt (nonMonEasyFun m)
          -- (Function.update _ k' v)`!
          have hbr_upd : mkNme (fun i => if nonMonEasyIdxEquiv m (Sum.inl i) =
            k' then v else .false)
              (fun j u => Function.update (mkNme (fun _ => .false)
                (fun j' v' => if j'.val = m ∧ ∀ r, v' r = false then .unknown else .false)) k' v
                (nonMonEasyIdxEquiv m (Sum.inr ⟨j, u⟩))) =
              Function.update (mkNme (fun _ => .false)
                (fun j' v' => if j'.val = m ∧
                  ∀ r, v' r = false then .unknown else .false)) k' v := by
            funext q
            cases h : (nonMonEasyIdxEquiv m).symm q with
            | inl i =>
              have hq : q = nonMonEasyIdxEquiv m (Sum.inl i) := by rw [← h, Equiv.apply_symm_apply]
              by_cases hik : nonMonEasyIdxEquiv m (Sum.inl i) = k'
              · rw [hq, hik]; simp [mkNme, ← hik]
              · rw [hq]; simp [mkNme, hik]
            | inr p =>
              have hq : q = nonMonEasyIdxEquiv m (Sum.inr p) := by rw [← h, Equiv.apply_symm_apply]
              simp [mkNme, h, ← hq]
          simp only [↓reduceDIte]
          have hfin_eq : mkNme (fun i => Fin.cases (motive := fun _ => K3) .false
              (fun r => if nonMonEasyIdxEquiv m (Sum.inl r) = k' then v else .false) i.succ)
              (fun j u =>
                if Fin.cons (α := fun _ => Bool) false u ⟨0, Nat.zero_lt_succ _⟩ = false then
                  Function.update (mkNme (fun _ => .false)
                    (fun j' v' => if j'.val = m ∧ ∀ r, v' r = false then .unknown else .false)) k' v
                    (nonMonEasyIdxEquiv m (Sum.inr ⟨⟨j.val + 1 - 1, by have := j.isLt; omega⟩,
                      fun r : Fin (j.val + 1 - 1) =>
                        (Fin.cons (α := fun _ => Bool) false u)
                          ⟨r.val + 1, by have := r.isLt; omega⟩⟩))
                else .false) =
              Function.update (mkNme (fun _ => .false)
                (fun j' v' => if j'.val = m ∧
                  ∀ r, v' r = false then .unknown else .false)) k' v := by
            have hp_eq : ∀ (j : Fin (m + 1)) (u : Fin j.val → Bool),
                (⟨⟨j.val + 1 - 1, by have := j.isLt; omega⟩,
                  fun r : Fin (j.val + 1 - 1) =>
                    (Fin.cons (α := fun _ => Bool) false u)
                      ⟨r.val + 1, by have := r.isLt; omega⟩⟩ :
                  (j' : Fin (m + 1)) × (Fin j'.val → Bool)) = ⟨j, u⟩ := fun j u => by
              have hje : (⟨j.val + 1 - 1, by have := j.isLt; omega⟩ : Fin (m + 1)) = j :=
                Fin.ext (by simp)
              refine Sigma.ext hje ?_
              have hcast : ∀ (r : Fin (m + 1)) (hr : r = j),
                  (fun i : Fin r.val => Fin.cons (α := fun _ => Bool) false u
                    ⟨i.val + 1, by have := i.isLt; subst hr; exact Nat.succ_lt_succ this⟩) ≍ u := by
                rintro _ rfl; exact heq_of_eq (funext fun _ => rfl)
              exact hcast _ hje
            rw [← hbr_upd]
            congr 1; funext j u
            have hc0 : Fin.cons (α := fun _ => Bool) false u ⟨0, Nat.zero_lt_succ _⟩ = false := rfl
            simp only [hc0, ↓reduceIte, hp_eq j u, mkNme, Equiv.symm_apply_apply]
          have hfin_eq' : mkNme (fun i => Fin.cases (motive := fun _ => K3) .false
              (fun r => if nonMonEasyIdxEquiv m (Sum.inl r) = k' then v else .false) i.succ)
              (fun j u =>
                if h0 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 2)).val = 0 then .false
                else if Fin.cons (α := fun _ => Bool) false u ⟨0, by omega⟩ = false then
                  Function.update (mkNme (fun _ => .false)
                    (fun j' v' => if j'.val = m ∧ ∀ r, v' r = false then .unknown else .false)) k' v
                    (nonMonEasyIdxEquiv m (Sum.inr ⟨⟨j.val + 1 - 1, by have := j.isLt; omega⟩,
                      fun r : Fin (j.val + 1 - 1) =>
                        (Fin.cons (α := fun _ => Bool) false u)
                          ⟨r.val + 1, by have := r.isLt; omega⟩⟩))
                else .false) =
              Function.update (mkNme (fun _ => .false)
                (fun j' v' => if j'.val = m ∧
                  ∀ r, v' r = false then .unknown else .false)) k' v := by
            simpa only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte] using hfin_eq
          rw [hfin_eq']
          rw [ih_val] at hv
          let xPrev : K3String (m + (2 ^ (m + 1) - 1)) :=
            mkNme (fun _ => .false)
              (fun j' v' => if j'.val = m ∧ ∀ r, v' r = false then .unknown else .false)
          cases hfv : hazardFreeExt (nonMonEasyFun m) (Function.update xPrev k' v) <;>
            simp_all [xPrev]
        let xPrev : K3String (m + (2 ^ (m + 1) - 1)) :=
          mkNme (fun _ => .false)
            (fun j' v' => if j'.val = m ∧ ∀ r, v' r = false then .unknown else .false)
        have hS0_not : iS0 ∉ (uSensitiveCoords (nonMonEasyFun m) xPrev).map embL := by
          intro h; obtain ⟨k', _, heq⟩ := Finset.mem_map.mp h
          cases hsym : (nonMonEasyIdxEquiv m).symm k' <;> simp [hembL, iS0, hsym] at heq
        have hY0_not : iY0 ∉ (uSensitiveCoords (nonMonEasyFun m) xPrev).map embL := by
          intro h; obtain ⟨k', _, heq⟩ := Finset.mem_map.mp h
          cases hsym : (nonMonEasyIdxEquiv m).symm k' with
          | inl i =>
            simp only [hembL, iY0, hsym, Equiv.apply_eq_iff_eq, reduceCtorEq] at heq
          | inr p =>
            simp only [hembL, iY0, hsym, Equiv.apply_eq_iff_eq, Sum.inr.injEq] at heq
            have := congrArg (fun q : Σ j : Fin (m + 2), (Fin j.val → Bool) => q.1.val) heq
            simp at this
        have hne_SY : iS0 ≠ iY0 := by simp [iS0, iY0]
        have hsub : insert iS0 (insert iY0 ((uSensitiveCoords (nonMonEasyFun m) xPrev).map embL)) ⊆
            uSensitiveCoords (nonMonEasyFun (m + 1)) x0 :=
          Finset.insert_subset hS0 (Finset.insert_subset hY0 hImg)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne_SY, hS0_not]),
          Finset.card_insert_of_notMem hY0_not, Finset.card_map] at hcard
        have ih_card' : 2 * m + 1 ≤ (uSensitiveCoords (nonMonEasyFun m) xPrev).card := ih_card
        change 2 * (m + 1) + 1 ≤ (uSensitiveCoords (nonMonEasyFun (m + 1)) x0).card
        omega
    have hsu_n := (hsu n).2
    rw [TernaryTree.le_uDepth_iff]
    intro t ht
    let x0 : K3String (n + (2 ^ (n + 1) - 1)) :=
      mkNme (fun _ => .false) (fun j v => if j.val = n ∧ ∀ r, v r = false then .unknown else .false)
    have hqsub : uSensitiveCoords (nonMonEasyFun n) x0 ⊆ t.queries x0 := by
      intro i hi
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
      by_contra hnot
      have heq := t.eval_eq_of_forall_mem_queries (x := x0) (y :=
        Function.update x0 i v) fun j hj => by
        have hji : j ≠ i := fun h => hnot (h ▸ hj)
        exact Function.update_of_ne hji _ _
      rw [ht, ht] at heq
      exact hv heq
    exact hsu_n.trans ((Finset.card_le_card hqsub).trans (t.card_queries_le_depth x0))

end Papers.arxiv_2507_00148
