module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.SatCPDL
import Mathlib.Logic.Relation
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Pratt-Style Type-Elimination Algorithm for `CPDL` Satisfiability

Defines Warshall transitive closure (`warshallReflTrans`), local Hintikka consistency
(`cpdlLocalOk`), program evaluation (`evalAllProgs`), monotone elimination (`cpdlElimStep`),
and the decision procedure `cpdlSatDecide`.
-/

public section

namespace Papers.arxiv_2504_01733

/-! ### Warshall transitive closure & Pratt-style type elimination -/

/-- One Warshall pivot step `k` on an `M × M` flattened Boolean matrix. -/
@[expose] def warshallStep (M : ℕ) (mat : List Bool) (k : ℕ) : List Bool :=
  (List.range (M * M)).map fun idx =>
    let u := idx / M
    let v := idx % M
    mat.getD idx false || (mat.getD (u * M + k) false && mat.getD (k * M + v) false)

/-- Reflexive-transitive closure of an `M × M` flattened Boolean matrix via Warshall's algorithm. -/
@[expose] def warshallReflTrans (M : ℕ) (mat : List Bool) : List Bool :=
  let init := (List.range (M * M)).map fun idx =>
    (idx / M == idx % M) || mat.getD idx false
  (List.range M).foldl (warshallStep M) init

private theorem warshallStep_length (M : ℕ) (mat : List Bool) (k : ℕ) :
    (warshallStep M mat k).length = M * M := by
  simp [warshallStep]

theorem warshallReflTrans_iff (M : ℕ) (mat : List Bool) {u v : ℕ} (hu : u < M) (hv : v < M) :
    (warshallReflTrans M mat).getD (u * M + v) false = true ↔
    Relation.ReflTransGen
      (fun x y : Fin M => mat.getD (x.val * M + y.val) false = true) ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold warshallReflTrans
  set init := (List.range (M * M)).map fun idx => (idx / M == idx % M) || mat.getD idx false
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le u) hu
  have hidx_lt : ∀ x y, x < M → y < M → x * M + y < M * M := fun x y hx hy => by nlinarith
  have hdiv : ∀ x y, y < M → (x * M + y) / M = x := fun x y hy => by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt hy, zero_add]
  have hmod : ∀ x y, y < M → (x * M + y) % M = y := fun x y hy => by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  let R : Fin M → Fin M → Prop := fun a b => mat.getD (a.val * M + b.val) false = true
  have hinv : ∀ k ≤ M,
      (∀ (x y : Fin M),
        ((List.range k).foldl (warshallStep M) init).getD (x.val * M + y.val) false = true ↔
        ∃ l : List (Fin M), (∀ w ∈ l, w.val < k) ∧
          (x = y ∨ List.IsChain R (x :: (l ++ [y])))) := by
    intro k
    induction k with
    | zero =>
      intro _ x y
      have hlt := hidx_lt x.val y.val x.isLt y.isLt
      simp only [List.range_zero, List.foldl_nil, init, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some,
        hdiv x.val y.val y.isLt, hmod x.val y.val y.isLt, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (heq | hmat)
        · exact ⟨[], by simp, Or.inl (Fin.ext heq)⟩
        · exact ⟨[], by simp, Or.inr (by simpa [R, List.getD_eq_getElem?_getD] using hmat)⟩
      · rintro ⟨l, hl, hxy | hch⟩
        · exact Or.inl (congrArg Fin.val hxy)
        · cases l with
          | nil => exact Or.inr (by simpa [R, List.getD_eq_getElem?_getD] using hch)
          | cons w ws => exact absurd (hl w (List.mem_cons_self ..)) (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk x y
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range k).foldl (warshallStep M) init
      have hlt := hidx_lt x.val y.val x.isLt y.isLt
      unfold warshallStep
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
      simp only [Option.map_some, Option.getD_some, hdiv x.val y.val y.isLt,
        hmod x.val y.val y.isLt, Bool.or_eq_true, Bool.and_eq_true]
      have hprev := ih (by omega)
      have hkFin : k < M := by omega
      rw [hprev x y, hprev x ⟨k, hkFin⟩, hprev ⟨k, hkFin⟩ y]
      constructor
      · rintro (⟨l, hl, h⟩ | ⟨⟨l₁, hl₁, h₁⟩, ⟨l₂, hl₂, h₂⟩⟩)
        · exact ⟨l, fun w hw => Nat.lt_succ_of_lt (hl w hw), h⟩
        · rcases h₁ with rfl | hc₁
          · exact ⟨l₂, fun w hw => Nat.lt_succ_of_lt (hl₂ w hw), h₂⟩
          · rcases h₂ with rfl | hc₂
            · exact ⟨l₁, fun w hw => Nat.lt_succ_of_lt (hl₁ w hw), Or.inr hc₁⟩
            · refine ⟨l₁ ++ ⟨k, hkFin⟩ :: l₂, ?_, Or.inr ?_⟩
              · intro w hw
                simp only [List.mem_append, List.mem_cons] at hw
                rcases hw with h | rfl | h
                · exact Nat.lt_succ_of_lt (hl₁ w h)
                · exact Nat.lt_succ_self k
                · exact Nat.lt_succ_of_lt (hl₂ w h)
              · suffices ∀ (a : Fin M) (xs : List (Fin M)),
                    List.IsChain R (a :: (xs ++ [⟨k, hkFin⟩])) →
                    List.IsChain R (⟨k, hkFin⟩ :: (l₂ ++ [y])) →
                    List.IsChain R (a :: ((xs ++ ⟨k, hkFin⟩ :: l₂) ++ [y])) from
                  this x l₁ hc₁ hc₂
                intro a xs
                induction xs generalizing a with
                | nil =>
                  intro hc1 hc2
                  simp only [List.nil_append, List.cons_append] at hc1 ⊢
                  rw [List.isChain_cons_cons] at hc1 ⊢
                  exact ⟨hc1.1, hc2⟩
                | cons w ws ihw =>
                  intro hc1 hc2
                  simp only [List.cons_append] at hc1 ⊢
                  rw [List.isChain_cons_cons] at hc1 ⊢
                  exact ⟨hc1.1, ihw w hc1.2 hc2⟩
      · rintro ⟨l, hl, hxy | hch⟩
        · exact Or.inl ⟨[], by simp, Or.inl hxy⟩
        · by_cases hmem : (⟨k, hkFin⟩ : Fin M) ∈ l
          · have hfirst : ∀ (ls : List (Fin M)), (⟨k, hkFin⟩ : Fin M) ∈ ls →
                ∃ pre suf, ls = pre ++ ⟨k, hkFin⟩ :: suf ∧ (⟨k, hkFin⟩ : Fin M) ∉ pre := by
              intro ls
              induction ls with
              | nil => intro h; simp at h
              | cons a as iha =>
                intro h
                by_cases ha : a = ⟨k, hkFin⟩
                · subst ha; exact ⟨[], as, rfl, by simp⟩
                · rcases iha (by
                      rcases List.mem_cons.mp h with rfl | h'
                      · exact absurd rfl ha
                      · exact h') with ⟨pre, suf, rfl, hnp⟩
                  exact ⟨a :: pre, suf, rfl, fun hm => by
                    rcases List.mem_cons.mp hm with rfl | h'
                    · exact ha rfl
                    · exact hnp h'⟩
            have hlast : ∀ (ls : List (Fin M)), (⟨k, hkFin⟩ : Fin M) ∈ ls →
                ∃ pre suf, ls = pre ++ ⟨k, hkFin⟩ :: suf ∧ (⟨k, hkFin⟩ : Fin M) ∉ suf := by
              intro ls h
              rcases hfirst ls.reverse (List.mem_reverse.mpr h) with ⟨pre, suf, heq, hnp⟩
              refine ⟨suf.reverse, pre.reverse, ?_, fun hm => hnp (List.mem_reverse.mp hm)⟩
              have := congrArg List.reverse heq
              simpa [List.reverse_append] using this
            have hsplit_left : ∀ (a : Fin M) (pre suf : List (Fin M)),
                List.IsChain R (a :: ((pre ++ ⟨k, hkFin⟩ :: suf) ++ [y])) →
                List.IsChain R (a :: (pre ++ [⟨k, hkFin⟩])) := by
              intro a pre suf
              induction pre generalizing a with
              | nil =>
                intro h
                simp only [List.nil_append, List.cons_append] at h ⊢
                rw [List.isChain_cons_cons] at h ⊢
                exact ⟨h.1, List.isChain_singleton _⟩
              | cons w ws ihw =>
                intro h
                simp only [List.cons_append] at h ⊢
                rw [List.isChain_cons_cons] at h ⊢
                exact ⟨h.1, ihw w h.2⟩
            have hsplit_right : ∀ (a : Fin M) (pre suf : List (Fin M)),
                List.IsChain R (a :: ((pre ++ ⟨k, hkFin⟩ :: suf) ++ [y])) →
                List.IsChain R (⟨k, hkFin⟩ :: (suf ++ [y])) := by
              intro a pre suf
              induction pre generalizing a with
              | nil =>
                intro h
                simp only [List.nil_append, List.cons_append] at h
                exact (List.isChain_cons_cons.mp h).2
              | cons w ws ihw =>
                intro h
                simp only [List.cons_append] at h
                exact ihw w (List.isChain_cons_cons.mp h).2
            rcases hfirst l hmem with ⟨pre, suf, heq1, hnp⟩
            rcases hlast l hmem with ⟨pre2, suf2, heq2, hns⟩
            right
            refine ⟨⟨pre, fun w hw => ?_, Or.inr ?_⟩, ⟨suf2, fun w hw => ?_, Or.inr ?_⟩⟩
            · have h1 := hl w (by rw [heq1]; simp [hw])
              have hne : w.val ≠ k := fun he =>
                hnp ((show (⟨k, hkFin⟩ : Fin M) = w from Fin.ext he.symm) ▸ hw)
              omega
            · rw [heq1] at hch
              exact hsplit_left x pre suf hch
            · have h1 := hl w (by rw [heq2]; simp [hw])
              have hne : w.val ≠ k := fun he =>
                hns ((show (⟨k, hkFin⟩ : Fin M) = w from Fin.ext he.symm) ▸ hw)
              omega
            · rw [heq2] at hch
              exact hsplit_right x pre2 suf2 hch
          · refine Or.inl ⟨l, fun w hw => ?_, Or.inr hch⟩
            have h1 := hl w hw
            have hne : w.val ≠ k := fun he =>
              hmem ((show (⟨k, hkFin⟩ : Fin M) = w from Fin.ext he.symm) ▸ hw)
            omega
  rw [hinv M le_rfl ⟨u, hu⟩ ⟨v, hv⟩]
  constructor
  · rintro ⟨l, _, heq | hch⟩
    · rw [heq]
    · suffices ∀ (a : Fin M) (ls : List (Fin M)),
          List.IsChain R (a :: (ls ++ [⟨v, hv⟩])) → Relation.ReflTransGen R a ⟨v, hv⟩ from
        this ⟨u, hu⟩ l hch
      intro a ls
      induction ls generalizing a with
      | nil => intro hc; exact Relation.ReflTransGen.single (by simpa using hc)
      | cons w ws ih =>
        intro hc
        simp only [List.cons_append, List.isChain_cons_cons] at hc
        exact Relation.ReflTransGen.head hc.1 (ih w hc.2)
  · intro hrt
    suffices ∀ (a b : Fin M), Relation.ReflTransGen R a b →
        ∃ l : List (Fin M), (∀ w ∈ l, w.val < M) ∧ (a = b ∨ List.IsChain R (a :: (l ++ [b]))) from
      this ⟨u, hu⟩ ⟨v, hv⟩ hrt
    intro a b hrt'
    induction hrt' using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], by simp, Or.inl rfl⟩
    | @head a₁ a₂ hab _ ih =>
      rcases ih with ⟨l, _, rfl | hc⟩
      · exact ⟨[], by simp, Or.inr (by simpa using hab)⟩
      · exact ⟨a₂ :: l, fun w _ => w.isLt, Or.inr (by simp [List.isChain_cons_cons, hab, hc])⟩

/-- Local Hintikka consistency of bit-encoded type `m` on closure list `fl`. -/
@[expose] def cpdlLocalOk (fl : List (List CPDLToken)) (m : ℕ) : Bool :=
  (List.range fl.length).all fun i =>
    let toks := fl.getD i []
    let b := m.testBit i
    let lens := cpdlLens toks
    match toks with
    | (.neg, _) :: rest =>
      b == !(m.testBit (fl.idxOf rest))
    | (.imp, _) :: rest =>
      let l1 := lens.getD 1 1
      b == (!(m.testBit (fl.idxOf (rest.take l1))) || m.testBit (fl.idxOf (rest.drop l1)))
    | (.box, _) :: rest =>
      let lp := lens.getD 1 1
      let ptoks := rest.take lp
      let ftoks := rest.drop lp
      let plens := cpdlLens ptoks
      match ptoks with
      | (.univ, _) :: _ => !b || m.testBit (fl.idxOf ftoks)
      | (.test, _) :: prest =>
        b == (!(m.testBit (fl.idxOf prest)) || m.testBit (fl.idxOf ftoks))
      | (.cup, _) :: prest =>
        let l1 := plens.getD 1 1
        let f1 := (.box, 0) :: (prest.take l1 ++ ftoks)
        let f2 := (.box, 0) :: (prest.drop l1 ++ ftoks)
        b == (m.testBit (fl.idxOf f1) && m.testBit (fl.idxOf f2))
      | (.seq, _) :: prest =>
        let l1 := plens.getD 1 1
        let f2 := (.box, 0) :: (prest.drop l1 ++ ftoks)
        let f1 := (.box, 0) :: (prest.take l1 ++ f2)
        b == m.testBit (fl.idxOf f1)
      | (.star, _) :: prest =>
        let f1 := (.box, 0) :: (prest ++ toks)
        b == (m.testBit (fl.idxOf ftoks) && m.testBit (fl.idxOf f1))
      | _ => true
    | _ => true

/-- Whether two types `m₁, m₂` agree on all `[ν]ψ` formulas in `fl`. -/
@[expose] def cpdlSameUniv (fl : List (List CPDLToken)) (m₁ m₂ : ℕ) : Bool :=
  (List.range fl.length).all fun i =>
    match fl.getD i [] with
    | (.box, _) :: (.univ, _) :: _ => m₁.testBit i == m₂.testBit i
    | _ => true

/-- Whether `(m₁, m₂)` is an admissible atomic `a`-edge (preserving `[ν]`-profile and `[a]ψ`). -/
@[expose] def cpdlEdgeOk (fl : List (List CPDLToken)) (a : ℕ) (m₁ m₂ : ℕ) : Bool :=
  cpdlSameUniv fl m₁ m₂ &&
  (List.range fl.length).all fun i =>
    match fl.getD i [] with
    | (.box, _) :: (.act, b) :: ftoks =>
      if b == a then !(m₁.testBit i) || m₂.testBit (fl.idxOf ftoks) else true
    | _ => true

/-- Evaluate one program `ptoks` into an `M × M` flattened Boolean matrix, given previously
evaluated matrices `mats` for `progs` (in reverse preorder) and current `alive` vector. -/
@[expose] def evalOneProg (fl : List (List CPDLToken)) (progs : List (List CPDLToken))
    (M : ℕ) (alive : List Bool) (mats : List (List Bool)) (ptoks : List CPDLToken) : List Bool :=
  let plens := cpdlLens ptoks
  match ptoks with
  | (.act, a) :: _ =>
    (List.range (M * M)).map fun idx =>
      let u := idx / M; let v := idx % M
      alive.getD u false && alive.getD v false && cpdlEdgeOk fl a u v
  | (.univ, _) :: _ =>
    (List.range (M * M)).map fun idx =>
      let u := idx / M; let v := idx % M
      alive.getD u false && alive.getD v false && cpdlSameUniv fl u v
  | (.test, _) :: ftoks =>
    let fi := fl.idxOf ftoks
    (List.range (M * M)).map fun idx =>
      let u := idx / M; let v := idx % M
      alive.getD u false && (u == v) && u.testBit fi
  | (.cup, _) :: prest =>
    let l1 := plens.getD 1 1
    let m1 := mats.getD (progs.idxOf (prest.take l1)) []
    let m2 := mats.getD (progs.idxOf (prest.drop l1)) []
    (List.range (M * M)).map fun idx => m1.getD idx false || m2.getD idx false
  | (.seq, _) :: prest =>
    let l1 := plens.getD 1 1
    let m1 := mats.getD (progs.idxOf (prest.take l1)) []
    let m2 := mats.getD (progs.idxOf (prest.drop l1)) []
    (List.range (M * M)).map fun idx =>
      let u := idx / M; let v := idx % M
      (List.range M).any fun w => m1.getD (u * M + w) false && m2.getD (w * M + v) false
  | (.star, _) :: prest =>
    let m1 := mats.getD (progs.idxOf prest) []
    let base := (List.range (M * M)).map fun idx =>
      let u := idx / M; let v := idx % M
      alive.getD u false && alive.getD v false && m1.getD idx false
    let rt := warshallReflTrans M base
    (List.range (M * M)).map fun idx =>
      let u := idx / M; let v := idx % M
      alive.getD u false && alive.getD v false && rt.getD idx false
  | _ => List.replicate (M * M) false

/-- Compute `M × M` matrices for all programs in `progs`. -/
@[expose] def evalAllProgs (fl : List (List CPDLToken)) (progs : List (List CPDLToken))
    (M : ℕ) (alive : List Bool) : List (List Bool) :=
  progs.foldl (fun mats ptoks => mats ++ [evalOneProg fl progs M alive mats ptoks]) []

/-- One elimination round on `alive` (length `M`): drop types lacking a witness for some
negated `[a]ψ`, `[ν]ψ`, or `[π*]ψ`. -/
@[expose] def cpdlElimStep (fl : List (List CPDLToken)) (progs : List (List CPDLToken))
    (M : ℕ) (alive : List Bool) : List Bool :=
  let mats := evalAllProgs fl progs M alive
  (List.range M).map fun u =>
    alive.getD u false &&
    (List.range fl.length).all fun i =>
      if u.testBit i then true
      else
        let toks := fl.getD i []
        let lens := cpdlLens toks
        match toks with
        | (.box, _) :: rest =>
          let lp := lens.getD 1 1
          let ptoks := rest.take lp
          let ftoks := rest.drop lp
          let fi := fl.idxOf ftoks
          match ptoks with
          | (.act, a) :: _ =>
            (List.range M).any fun v =>
              alive.getD v false && cpdlEdgeOk fl a u v && !(v.testBit fi)
          | (.univ, _) :: _ =>
            (List.range M).any fun v =>
              alive.getD v false && cpdlSameUniv fl u v && !(v.testBit fi)
          | (.star, _) :: _ =>
            let mat := mats.getD (progs.idxOf ptoks) []
            (List.range M).any fun v =>
              alive.getD v false && mat.getD (u * M + v) false && !(v.testBit fi)
          | _ => true
        | _ => true

/-- Pratt-style type-elimination decision procedure `Ψ(φ, M)` for `CPDL` satisfiability
(intended to be invoked with `M = 2 ^ φ.tokens.length`). -/
@[expose] def cpdlSatDecide (p : CPDLFormula × ℕ) : Bool :=
  let φ := p.1
  let M := p.2
  let fl := cpdlFLTokens φ
  let progs := cpdlProgTokens φ
  let init := (List.range M).map (cpdlLocalOk fl)
  let final := (cpdlElimStep fl progs M)^[M] init
  let phiIdx := fl.idxOf φ.tokens
  (List.range M).any fun u => final.getD u false && u.testBit phiIdx


theorem cpdlElimStep_length (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool) :
    (cpdlElimStep fl progs M alive).length = M := by
  simp [cpdlElimStep]

theorem cpdlElimStep_mono (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool)
    (u : ℕ) (h : (cpdlElimStep fl progs M alive).getD u false = true) :
    alive.getD u false = true := by
  unfold cpdlElimStep at h
  by_cases hu : u < M
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu,
      Option.map_some] at h
    exact (Bool.and_eq_true _ _ |>.mp h).1
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (by simp; omega : (List.range M).length ≤ u),
      Option.map_none, Option.getD_none] at h
    exact absurd h (by decide)

theorem cpdlElimStep_fixpoint (fl progs : List (List CPDLToken)) (M : ℕ)
    (init : List Bool) (hinit : init.length = M) :
    cpdlElimStep fl progs M ((cpdlElimStep fl progs M)^[M] init) =
      (cpdlElimStep fl progs M)^[M] init := by
  let f := cpdlElimStep fl progs M
  have hlen : ∀ k, (f^[k] init).length = M := by
    intro k
    cases k with
    | zero => exact hinit
    | succ k => rw [Function.iterate_succ_apply']; exact cpdlElimStep_length ..
  have hcount_le : ∀ k, (f^[k + 1] init).countP id ≤ (f^[k] init).countP id := by
    intro k
    have h1 : ∀ l : List Bool, l.countP id =
      (List.range l.length).countP (fun i => l.getD i false) := by
      intro l
      induction l with
      | nil => simp
      | cons b bs ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons,
          List.countP_map, ih]
        simp [Function.comp_def]
    rw [h1, h1, hlen (k + 1), hlen k]
    refine List.countP_mono_left fun i _ hi => ?_
    rw [Function.iterate_succ_apply'] at hi
    exact cpdlElimStep_mono fl progs M (f^[k] init) i hi
  have hcount_eq : ∀ k, (f^[k + 1] init).countP id = (f^[k] init).countP id →
      f^[k + 1] init = f^[k] init := by
    intro k heq
    apply List.ext_getElem (by rw [hlen, hlen])
    intro i hi1 hi2
    have h1 : ∀ a b : Bool, (a = true → b = true) → a = b ∨ (a = false ∧ b = true) := by
      intro a b h; cases a <;> cases b <;> simp_all
    by_contra hne
    have himp : ∀ j < M, (f^[k + 1] init).getD j false = true →
        (f^[k] init).getD j false = true := fun j _ hj => by
      rw [Function.iterate_succ_apply'] at hj; exact cpdlElimStep_mono fl progs M _ j hj
    have hlt_i : i < M := by rw [hlen] at hi1; exact hi1
    have hgi1 : (f^[k + 1] init).getD i false = (f^[k + 1] init)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
    have hgi2 : (f^[k] init).getD i false = (f^[k] init)[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    have hstrict : (f^[k + 1] init).getD i false = false ∧ (f^[k] init).getD i false = true := by
      rcases h1 _ _ (himp i hlt_i) with he | hs
      · exact absurd (by rw [← hgi1, ← hgi2]; exact he) hne
      · exact hs
    have hcnt : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
        (∀ j < l₁.length, l₁.getD j false = true → l₂.getD j false = true) →
        (∃ j < l₁.length, l₁.getD j false = false ∧ l₂.getD j false = true) →
        l₁.countP id < l₂.countP id := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _ ⟨j, hj, _⟩; simp at hj
      | cons a as ih =>
        intro l₂ hl hle ⟨j, hj, hfa, htb⟩
        cases l₂ with
        | nil => simp at hl
        | cons b bs =>
          have hl' : as.length = bs.length := by simpa using hl
          have hj' : j < as.length + 1 := by simpa using hj
          have hle_tl : ∀ r < as.length, as.getD r false = true → bs.getD r false = true :=
            fun r hr h => hle (r + 1) (by simp; omega) (by simpa using h)
          have hcnt_tl : as.countP id ≤ bs.countP id := by
            have h1 : ∀ l : List Bool, l.countP id =
                (List.range l.length).countP (fun r => l.getD r false) := by
              intro l; induction l with
              | nil => simp
              | cons c cs ihc =>
                rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_cons,
                  List.countP_map, ihc]; simp [Function.comp_def]
            rw [h1 as, h1 bs, hl']
            exact List.countP_mono_left fun r hr => hle_tl r (by rw [List.mem_range] at hr; omega)
          cases j with
          | zero =>
            simp only [List.getD_cons_zero] at hfa htb
            subst hfa; subst htb
            simp only [List.countP_cons, id_eq, Bool.false_eq_true, ↓reduceIte]; omega
          | succ j =>
            have hlt_tl := ih bs hl' hle_tl ⟨j, by omega, by simpa using hfa, by simpa using htb⟩
            have h0 := hle 0 (by simp)
            simp only [List.getD_cons_zero] at h0
            cases a <;> cases b <;> simp_all
    have := hcnt (f^[k + 1] init) (f^[k] init) (by rw [hlen, hlen])
      (fun j hj => himp j (by rw [hlen] at hj; exact hj)) ⟨i, hi1, hstrict⟩
    omega
  have hex : ∃ k ≤ M, f^[k + 1] init = f^[k] init := by
    by_contra hno
    push Not at hno
    have hdec : ∀ k ≤ M + 1, (f^[k] init).countP id + k ≤ init.countP id := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hle := hcount_le k
        have hne : (f^[k + 1] init).countP id ≠ (f^[k] init).countP id :=
          fun heq => hno k (by omega) (hcount_eq k heq)
        have := ih (by omega)
        omega
    have h1 := hdec (M + 1) le_rfl
    have h2 : init.countP id ≤ M := (List.countP_le_length).trans (le_of_eq hinit)
    omega
  rcases hex with ⟨k, hk, hfix⟩
  have hconst : ∀ m, f^[k + m] init = f^[k] init := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [show k + (m + 1) = (k + m) + 1 by omega, Function.iterate_succ_apply' f (k + m) init,
        ihm, ← Function.iterate_succ_apply' f k init, hfix]
  have hM := hconst (M - k)
  rw [show k + (M - k) = M by omega] at hM
  change f (f^[M] init) = f^[M] init
  rw [hM, ← Function.iterate_succ_apply' f k init, hfix]

theorem cpdlSameUniv_refl (fl : List (List CPDLToken)) (u : ℕ) :
    cpdlSameUniv fl u u = true := by
  unfold cpdlSameUniv
  rw [List.all_eq_true]
  intro i _
  cases fl.getD i [] with
  | nil => rfl
  | cons t ts =>
    cases t with
    | mk k n =>
      cases k <;> try rfl
      cases ts with
      | nil => rfl
      | cons t2 ts2 =>
        cases t2 with
        | mk k2 n2 => cases k2 <;> simp

theorem cpdlSameUniv_symm (fl : List (List CPDLToken)) (u v : ℕ)
    (h : cpdlSameUniv fl u v = true) : cpdlSameUniv fl v u = true := by
  unfold cpdlSameUniv at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro i hi
  have := h i hi
  cases hget : fl.getD i [] with
  | nil => rfl
  | cons t ts =>
    rw [hget] at this
    cases t with
    | mk k n =>
      cases k <;> try rfl
      cases ts with
      | nil => rfl
      | cons t2 ts2 =>
        cases t2 with
        | mk k2 n2 =>
          cases k2 <;> try rfl
          simpa [beq_iff_eq] using (by simpa [beq_iff_eq] using this : u.testBit i =
            v.testBit i).symm

theorem cpdlSameUniv_trans (fl : List (List CPDLToken)) (u v w : ℕ)
    (h1 : cpdlSameUniv fl u v = true) (h2 : cpdlSameUniv fl v w = true) :
    cpdlSameUniv fl u w = true := by
  unfold cpdlSameUniv at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro i hi
  have ha := h1 i hi; have hb := h2 i hi
  cases hget : fl.getD i [] with
  | nil => rfl
  | cons t ts =>
    rw [hget] at ha hb
    cases t with
    | mk k n =>
      cases k <;> try rfl
      cases ts with
      | nil => rfl
      | cons t2 ts2 =>
        cases t2 with
        | mk k2 n2 =>
          cases k2 <;> try rfl
          simp only [beq_iff_eq] at ha hb ⊢
          exact ha.trans hb

theorem evalAllProgs_length (fl progs : List (List CPDLToken)) (M : ℕ)
    (alive : List Bool) :
    (evalAllProgs fl progs M alive).length = progs.length := by
  unfold evalAllProgs
  suffices ∀ (l : List (List CPDLToken)) (mats : List (List Bool)),
      (l.foldl (fun ms p => ms ++ [evalOneProg fl progs M alive ms p]) mats).length =
        mats.length + l.length by
    simpa using this progs []
  intro l
  induction l with
  | nil => intro mats; simp
  | cons p ps ih =>
    intro mats
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem evalAllProgs_getElem_eq (fl progs : List (List CPDLToken)) (M : ℕ)
    (alive : List Bool) :
    (evalAllProgs fl progs M alive).length = progs.length ∧
    ∀ i (hi : i < progs.length),
      (evalAllProgs fl progs M alive)[i]'(by rw [evalAllProgs_length]; exact hi) =
        evalOneProg fl progs M alive ((evalAllProgs fl progs M alive).take i) (progs[i]'hi) := by
  refine ⟨evalAllProgs_length fl progs M alive, ?_⟩
  suffices h : ∀ (l : List (List CPDLToken)) (mats : List (List Bool)),
      (l.foldl (fun ms p => ms ++ [evalOneProg fl progs M alive ms p]) mats).length =
        mats.length + l.length ∧
      (l.foldl (fun ms p => ms ++ [evalOneProg fl progs M alive ms p]) mats).take mats.length =
        mats ∧
      ∀ (j : ℕ) (hj : j < l.length),
        (l.foldl (fun ms p => ms ++ [evalOneProg fl progs M alive ms p]) mats).getD
          (mats.length + j) [] =
        evalOneProg fl progs M alive
          ((l.foldl (fun ms p => ms ++ [evalOneProg fl progs M alive ms p]) mats).take
            (mats.length + j)) (l[j]'hj) by
    intro i hi
    have h0 := h progs []
    have hget := h0.2.2 i hi
    simp only [List.length_nil, Nat.zero_add] at hget
    have hi' : i < (evalAllProgs fl progs M alive).length := by
      rw [evalAllProgs_length]; exact hi
    have hLHS : (evalAllProgs fl progs M alive).getD i [] =
        (evalAllProgs fl progs M alive)[i]'hi' := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    rw [← hLHS]
    exact hget
  intro l
  induction l with
  | nil => intro mats; exact ⟨by simp, by simp, fun _ hj => by simp at hj⟩
  | cons p ps ih =>
    intro mats
    simp only [List.foldl_cons]
    set mats' := mats ++ [evalOneProg fl progs M alive mats p]
    have hrec := ih mats'
    have hm'len : mats'.length = mats.length + 1 := by simp [mats']
    refine ⟨by rw [hrec.1, hm'len, List.length_cons]; omega, ?_, ?_⟩
    · have htake := hrec.2.1
      have : ((ps.foldl (fun ms q => ms ++ [evalOneProg fl progs M alive ms q]) mats').take
          mats'.length).take mats.length = mats'.take mats.length :=
            congrArg (List.take mats.length) htake
      rw [List.take_take, min_eq_left (by omega : mats.length ≤ mats'.length)] at this
      simpa [mats'] using this
    · intro j hj
      cases j with
      | zero =>
        have htake := hrec.2.1
        have hget : (ps.foldl (fun ms q => ms ++ [evalOneProg fl progs M alive ms q]) mats').getD
            mats.length [] = mats'.getD mats.length [] := by
          have h1 : (ps.foldl (fun ms q => ms ++ [evalOneProg fl progs M alive ms q]) mats')[
              mats.length]? =
              ((ps.foldl (fun ms q => ms ++ [evalOneProg fl progs M alive ms q]) mats').take
                mats'.length)[mats.length]? := by
            rw [List.getElem?_take_of_lt (by omega : mats.length < mats'.length)]
          rw [List.getD_eq_getElem?_getD, h1, htake, ← List.getD_eq_getElem?_getD]
        have htake0 : (ps.foldl (fun ms q => ms ++ [evalOneProg fl progs M alive ms q]) mats').take
            mats.length = mats := by
          have : ((ps.foldl (fun ms q => ms ++ [evalOneProg fl progs M alive ms q]) mats').take
              mats'.length).take mats.length = mats'.take mats.length :=
                congrArg (List.take mats.length) htake
          rw [List.take_take, min_eq_left (by omega : mats.length ≤ mats'.length)] at this
          simpa [mats'] using this
        simp only [Nat.add_zero, List.getElem_cons_zero, hget, htake0]
        simp [mats', List.getD_eq_getElem?_getD]
      | succ j =>
        have := hrec.2.2 j (by simp at hj; omega)
        simpa [hm'len, Nat.add_assoc, Nat.add_comm 1 j] using this

/-- In `cpdlProgTokens φ`, every strict subprogram of `π` appears strictly before `π`. -/
theorem subprog_idxOf_lt_general (φ : CPDLFormula) {π₀ π : CPDLProgram}
    (hmem : π₀.tokens ∈ cpdlProgTokens φ) (off : ℕ) (hoff : 0 < off)
    (hpart : ∃ pre suf, pre.length = off ∧ π₀.tokens = pre ++ π.tokens ++ suf) :
    (cpdlProgTokens φ).idxOf π.tokens < (cpdlProgTokens φ).idxOf π₀.tokens := by
  have hdedup_lt : ∀ {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x y : α),
      (∃ i j : ℕ, i < j ∧ l[i]? = some x ∧ l[j]? = some y ∧ ∀ r < j, l[r]? ≠ some y) →
      (dedupList l).idxOf x < (dedupList l).idxOf y := by
    intro α _ _ l x y ⟨i, j, hij, hi, hj, hfirst⟩
    simp only [dedupList_def]
    have hsplit : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
    have hmem_pre : x ∈ l.take j := by
      have hi' : (l.take j)[i]? = some x := by rw [List.getElem?_take_of_lt hij]; exact hi
      exact List.mem_of_getElem? hi'
    have hnot_pre : y ∉ l.take j := by
      intro hmy
      rcases List.getElem_of_mem hmy with ⟨r, hr, hget⟩
      have hrj : r < j := by simp at hr; omega
      have hget' : l[r]? = some y := by
        rw [List.getElem_take] at hget
        rw [List.getElem?_eq_getElem (by simp at hr; omega), hget]
      exact hfirst r hrj hget'
    have hfold_ext : ∀ (xs acc : List α),
        ∃ suf, xs.foldl (fun a z => if a.elem z then a else a ++ [z]) acc = acc ++ suf := by
      intro xs
      induction xs with
      | nil => intro acc; exact ⟨[], by simp⟩
      | cons z zs ih =>
        intro acc; simp only [List.foldl_cons]
        split_ifs
        · exact ih acc
        · rcases ih (acc ++ [z]) with ⟨suf, hsuf⟩
          exact ⟨z :: suf, by simpa [List.append_assoc] using hsuf⟩
    have hacc_mem : ∀ (xs acc : List α) (z : α),
        z ∈ xs.foldl (fun a w => if a.elem w then a else a ++ [w]) acc ↔ z ∈ acc ∨ z ∈ xs := by
      intro xs
      induction xs with
      | nil => intro _ _; simp
      | cons w ws ih =>
        intro acc z; simp only [List.foldl_cons, ih, List.mem_cons]
        split_ifs with he
        · simp only [List.elem_eq_mem, decide_eq_true_eq] at he
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | rfl | h)
            · exact Or.inl h
            · exact Or.inl he
            · exact Or.inr h
        · simp only [List.mem_append, List.mem_singleton]; tauto
    rw [hsplit, List.foldl_append]
    set acc := (l.take j).foldl (fun a z => if a.elem z then a else a ++ [z]) []
    rcases hfold_ext (l.drop j) acc with ⟨suf, hsuf⟩
    rw [hsuf]
    have hx_acc : x ∈ acc := (hacc_mem (l.take j) [] x).mpr (Or.inr hmem_pre)
    have hy_not_acc : y ∉ acc := by
      intro hm; rcases (hacc_mem (l.take j) [] y).mp hm with h | h
      · simp at h
      · exact hnot_pre h
    have hx_lt : (acc ++ suf).idxOf x < acc.length := by
      rw [List.idxOf_append_of_mem hx_acc]; exact List.idxOf_lt_length_iff.mpr hx_acc
    have hy_ge : acc.length ≤ (acc ++ suf).idxOf y := by
      have hge : ∀ (xs : List α), y ∉ xs → xs.length ≤ (xs ++ suf).idxOf y := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons a as iha =>
          intro hnot
          have hne : a ≠ y := fun h => hnot (h ▸ List.mem_cons_self ..)
          have hnot' : y ∉ as := fun h => hnot (List.mem_cons_of_mem _ h)
          simp only [List.cons_append, List.idxOf_cons, beq_iff_eq, hne, ↓reduceIte,
            List.length_cons]
          have := iha hnot'; omega
      exact hge acc hy_not_acc
    omega
  rcases hpart with ⟨pre, suf, hpre_len, hπ₀⟩
  simp only [cpdlProgTokens_def] at hmem ⊢
  set filt := (List.range φ.tokens.length).reverse.filter fun i =>
    (φ.tokens.getD i (.atom, 0)).1.isProg
  set raw := filt.map fun i => (φ.tokens.drop i).take ((cpdlLens φ.tokens).getD i 1)
  have hmem_raw : π₀.tokens ∈ raw := (mem_dedupList raw _).mp hmem
  have hj_lt : raw.idxOf π₀.tokens < raw.length := List.idxOf_lt_length_iff.mpr hmem_raw
  set j := raw.idxOf π₀.tokens
  have hj_eq : raw[j]? = some π₀.tokens := by
    rw [List.getElem?_eq_getElem hj_lt]; exact congrArg some (List.getElem_idxOf hj_lt)
  have hj_first : ∀ r < j, raw[r]? ≠ some π₀.tokens := by
    intro r hr hreq
    have hrl : r < raw.length := lt_trans hr hj_lt
    have hget : raw[r] = π₀.tokens :=
      Option.some.inj ((List.getElem?_eq_getElem hrl).symm.trans hreq)
    have : j ≤ r := by
      have hidx_gen : ∀ (xs : List (List CPDLToken)) (k : ℕ) (hk : k < xs.length),
          xs.idxOf xs[k] ≤ k := by
        intro xs
        induction xs with
        | nil => intro k hk; simp at hk
        | cons a as ih =>
          intro k hk
          cases k with
          | zero => simp
          | succ k =>
            simp only [List.getElem_cons_succ, List.idxOf_cons]
            split_ifs
            · omega
            · have := ih k (by simp at hk; omega); omega
      have hidx := hidx_gen raw r hrl
      rwa [hget] at hidx
    omega
  have hfilt_dec : filt.Pairwise (· > ·) :=
    List.Pairwise.filter _ (List.pairwise_reverse.mpr (List.pairwise_lt_range.imp fun h => h))
  have hj_filt : j < filt.length := by simpa [raw] using hj_lt
  set pos := filt[j]'hj_filt
  have hpos_take : (φ.tokens.drop pos).take ((cpdlLens φ.tokens).getD pos 1) = π₀.tokens := by
    have hget : raw[j]'hj_lt = π₀.tokens := List.getElem_idxOf hj_lt
    simpa only [raw, List.getElem_map, pos] using hget
  have hpos_lt : pos < φ.tokens.length :=
    List.mem_range.mp (List.mem_reverse.mp (List.mem_filter.mp (List.getElem_mem hj_filt)).1)
  have hpos_drop : φ.tokens = φ.tokens.take pos ++ π₀.tokens ++
      φ.tokens.drop (pos + π₀.tokens.length) := by
    have h1 : φ.tokens.drop pos = π₀.tokens ++ (φ.tokens.drop pos).drop π₀.tokens.length := by
      have ht := List.take_append_drop ((cpdlLens φ.tokens).getD pos 1) (φ.tokens.drop pos)
      rw [hpos_take] at ht
      by_cases hle : (cpdlLens φ.tokens).getD pos 1 ≤ (φ.tokens.drop pos).length
      · have heq : (cpdlLens φ.tokens).getD pos 1 = π₀.tokens.length := by
          have := congrArg List.length hpos_take; rw [List.length_take, min_eq_left hle] at this
          exact this
        rw [← heq]; exact ht.symm
      · have h2 : (φ.tokens.drop pos).take ((cpdlLens φ.tokens).getD pos 1) = φ.tokens.drop pos :=
          List.take_of_length_le (by omega)
        rw [h2] at hpos_take; simp [hpos_take]
    conv_lhs => rw [← List.take_append_drop pos φ.tokens, h1]
    simp [List.append_assoc, List.drop_drop, Nat.add_comm]
  have hsp : φ.tokens = (φ.tokens.take pos ++ pre) ++ π.tokens ++
      (suf ++ φ.tokens.drop (pos + π₀.tokens.length)) := by
    conv_lhs => rw [hpos_drop]
    rw [hπ₀]
    simp only [List.append_assoc]
  have hpre_full_len : (φ.tokens.take pos ++ pre).length = pos + off := by
    rw [List.length_append, List.length_take_of_le (by omega), hpre_len]
  have hpos'_lt : pos + off < φ.tokens.length := by
    have hlen_sp := congrArg List.length hsp
    simp only [List.length_append, hpre_full_len] at hlen_sp
    have := π.tokens_length_pos; omega
  have hpos'_prog : (φ.tokens.getD (pos + off) (.atom, 0)).1.isProg = true := by
    rw [hsp, List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_right (by omega), hpre_full_len, Nat.sub_self]
    cases π <;> simp [CPDLProgram.tokens, CPDLKind.isProg_def]
  have hpos'_mem : pos + off ∈ filt :=
    List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr hpos'_lt), hpos'_prog⟩
  rcases List.getElem_of_mem hpos'_mem with ⟨i, hi_filt, hi_eq⟩
  have hij : i < j := by
    by_contra hge
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with hij_eq | hji
    · subst hij_eq
      change pos = pos + off at hi_eq
      omega
    · have hgt : filt[j] > filt[i] := List.pairwise_iff_getElem.mp hfilt_dec j i hj_filt hi_filt hji
      rw [hi_eq] at hgt; change pos > pos + off at hgt; omega
  have hi_raw : raw[i]? = some π.tokens := by
    have hlen_p := cpdlLens_getD_prog hsp
    rw [hpre_full_len] at hlen_p
    have htake_p : (φ.tokens.drop (pos + off)).take ((cpdlLens φ.tokens).getD (pos + off) 1) =
        π.tokens := by
      rw [hlen_p, hsp, List.append_assoc]
      conv_lhs => rw [← hpre_full_len]
      rw [List.drop_left, List.take_left]
    have hi_raw_lt : i < raw.length := by simpa [raw] using hi_filt
    rw [List.getElem?_eq_getElem hi_raw_lt]
    simp only [raw, List.getElem_map, hi_eq, htake_p]
  exact hdedup_lt raw π.tokens π₀.tokens ⟨i, j, hij, hi_raw, hj_eq, hj_first⟩


theorem subprog_idxOf_lt (φ : CPDLFormula) {π₁ π₂ : CPDLProgram}
    (hmem : (CPDLProgram.cup π₁ π₂).tokens ∈ cpdlProgTokens φ) :
    (cpdlProgTokens φ).idxOf π₁.tokens <
      (cpdlProgTokens φ).idxOf (CPDLProgram.cup π₁ π₂).tokens ∧
    (cpdlProgTokens φ).idxOf π₂.tokens <
      (cpdlProgTokens φ).idxOf (CPDLProgram.cup π₁ π₂).tokens :=
  ⟨subprog_idxOf_lt_general φ hmem 1 (by omega)
     ⟨[(.cup, 0)], π₂.tokens, rfl, by simp [CPDLProgram.tokens]⟩,
   subprog_idxOf_lt_general φ hmem (1 + π₁.tokens.length) (by omega)
     ⟨(.cup, 0) :: π₁.tokens, [], by simp; omega, by simp [CPDLProgram.tokens]⟩⟩

/-! ### Public equation API -/

section SatCPDLAlgAPI

theorem warshallStep_def (M : ℕ) (mat : List Bool) (k : ℕ) :
    warshallStep M mat k =
      (List.range (M * M)).map fun idx =>
        let u := idx / M
        let v := idx % M
        mat.getD idx false ||
          (mat.getD (u * M + k) false && mat.getD (k * M + v) false) := rfl
theorem warshallReflTrans_def (M : ℕ) (mat : List Bool) :
    warshallReflTrans M mat =
      let init := (List.range (M * M)).map fun idx =>
        (idx / M == idx % M) || mat.getD idx false
      (List.range M).foldl (warshallStep M) init := rfl
theorem cpdlSameUniv_def (fl : List (List CPDLToken)) (m₁ m₂ : ℕ) :
    cpdlSameUniv fl m₁ m₂ =
      (List.range fl.length).all fun i =>
        match fl.getD i [] with
        | (.box, _) :: (.univ, _) :: _ => m₁.testBit i == m₂.testBit i
        | _ => true := rfl
theorem cpdlEdgeOk_def (fl : List (List CPDLToken)) (a m₁ m₂ : ℕ) :
    cpdlEdgeOk fl a m₁ m₂ =
      (cpdlSameUniv fl m₁ m₂ &&
      (List.range fl.length).all fun i =>
        match fl.getD i [] with
        | (.box, _) :: (.act, b) :: ftoks =>
          if b == a then !(m₁.testBit i) || m₂.testBit (fl.idxOf ftoks) else true
        | _ => true) := rfl
theorem evalAllProgs_def (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool) :
    evalAllProgs fl progs M alive =
      progs.foldl (fun mats ptoks => mats ++ [evalOneProg fl progs M alive mats ptoks]) [] := rfl
theorem cpdlSatDecide_def (p : CPDLFormula × ℕ) :
    cpdlSatDecide p =
      let φ := p.1
      let M := p.2
      let fl := cpdlFLTokens φ
      let progs := cpdlProgTokens φ
      let init := (List.range M).map (cpdlLocalOk fl)
      let final := (cpdlElimStep fl progs M)^[M] init
      let phiIdx := fl.idxOf φ.tokens
      (List.range M).any fun u => final.getD u false && u.testBit phiIdx := rfl

theorem evalOneProg_act (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool)
    (mats : List (List Bool)) (a : ℕ) (rest : List CPDLToken) :
    evalOneProg fl progs M alive mats ((.act, a) :: rest) =
      (List.range (M * M)).map fun idx =>
        let u := idx / M; let v := idx % M
        alive.getD u false && alive.getD v false && cpdlEdgeOk fl a u v := rfl
theorem evalOneProg_univ (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool)
    (mats : List (List Bool)) (a : ℕ) (rest : List CPDLToken) :
    evalOneProg fl progs M alive mats ((.univ, a) :: rest) =
      (List.range (M * M)).map fun idx =>
        let u := idx / M; let v := idx % M
        alive.getD u false && alive.getD v false && cpdlSameUniv fl u v := rfl
theorem evalOneProg_test (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool)
    (mats : List (List Bool)) (a : ℕ) (rest : List CPDLToken) :
    evalOneProg fl progs M alive mats ((.test, a) :: rest) =
      let idxF := fl.idxOf rest
      (List.range (M * M)).map fun idx =>
        let u := idx / M; let v := idx % M
        alive.getD u false && (u == v) && u.testBit idxF := rfl
theorem evalOneProg_cup (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool)
    (mats : List (List Bool)) (a : ℕ) (rest : List CPDLToken) :
    evalOneProg fl progs M alive mats ((.cup, a) :: rest) =
      let plens := cpdlLens ((.cup, a) :: rest)
      let l1 := plens.getD 1 1
      let m1 := mats.getD (progs.idxOf (rest.take l1)) []
      let m2 := mats.getD (progs.idxOf (rest.drop l1)) []
      (List.range (M * M)).map fun idx => m1.getD idx false || m2.getD idx false := rfl
theorem evalOneProg_seq (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool)
    (mats : List (List Bool)) (a : ℕ) (rest : List CPDLToken) :
    evalOneProg fl progs M alive mats ((.seq, a) :: rest) =
      let plens := cpdlLens ((.seq, a) :: rest)
      let l1 := plens.getD 1 1
      let m1 := mats.getD (progs.idxOf (rest.take l1)) []
      let m2 := mats.getD (progs.idxOf (rest.drop l1)) []
      (List.range (M * M)).map fun idx =>
        let u := idx / M; let v := idx % M
        (List.range M).any fun w => m1.getD (u * M + w) false && m2.getD (w * M + v) false := rfl
theorem evalOneProg_star (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool)
    (mats : List (List Bool)) (a : ℕ) (rest : List CPDLToken) :
    evalOneProg fl progs M alive mats ((.star, a) :: rest) =
      let m1 := mats.getD (progs.idxOf rest) []
      let m1' := (List.range (M * M)).map fun idx =>
        let u := idx / M; let v := idx % M
        alive.getD u false && alive.getD v false && m1.getD idx false
      let rt := warshallReflTrans M m1'
      (List.range (M * M)).map fun idx =>
        let u := idx / M; let v := idx % M
        alive.getD u false && alive.getD v false && rt.getD idx false := rfl

theorem evalOneProg_length_eq (fl progs : List (List CPDLToken)) (M : ℕ)
    (alive : List Bool) (mats : List (List Bool)) (ptoks : List CPDLToken) :
    (evalOneProg fl progs M alive mats ptoks).length = M * M := by
  unfold evalOneProg
  cases ptoks with
  | nil => simp
  | cons hd rest => cases hd with | mk k n => cases k <;> simp

theorem cpdlLocalOk_def (fl : List (List CPDLToken)) (m : ℕ) :
    cpdlLocalOk fl m =
      (List.range fl.length).all fun i =>
        let toks := fl.getD i []
        let b := m.testBit i
        let lens := cpdlLens toks
        match toks with
        | (.neg, _) :: rest => b == !(m.testBit (fl.idxOf rest))
        | (.imp, _) :: rest =>
          let l1 := lens.getD 1 1
          b == (!(m.testBit (fl.idxOf (rest.take l1))) || m.testBit (fl.idxOf (rest.drop l1)))
        | (.box, _) :: rest =>
          let lp := lens.getD 1 1
          let ptoks := rest.take lp
          let ftoks := rest.drop lp
          let plens := cpdlLens ptoks
          match ptoks with
          | (.univ, _) :: _ => !b || m.testBit (fl.idxOf ftoks)
          | (.test, _) :: prest =>
            b == (!(m.testBit (fl.idxOf prest)) || m.testBit (fl.idxOf ftoks))
          | (.cup, _) :: prest =>
            let l1 := plens.getD 1 1
            let f1 := (.box, 0) :: (prest.take l1 ++ ftoks)
            let f2 := (.box, 0) :: (prest.drop l1 ++ ftoks)
            b == (m.testBit (fl.idxOf f1) && m.testBit (fl.idxOf f2))
          | (.seq, _) :: prest =>
            let l1 := plens.getD 1 1
            let f2 := (.box, 0) :: (prest.drop l1 ++ ftoks)
            let f1 := (.box, 0) :: (prest.take l1 ++ f2)
            b == m.testBit (fl.idxOf f1)
          | (.star, _) :: prest =>
            let f1 := (.box, 0) :: (prest ++ toks)
            b == (m.testBit (fl.idxOf ftoks) && m.testBit (fl.idxOf f1))
          | _ => true
        | _ => true := rfl

theorem cpdlElimStep_def (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool) :
    cpdlElimStep fl progs M alive =
      let mats := evalAllProgs fl progs M alive
      (List.range M).map fun u =>
        alive.getD u false &&
        (List.range fl.length).all fun i =>
          if u.testBit i then true
          else
            let toks := fl.getD i []
            let lens := cpdlLens toks
            match toks with
            | (.box, _) :: rest =>
              let lp := lens.getD 1 1
              let ptoks := rest.take lp
              let ftoks := rest.drop lp
              let fi := fl.idxOf ftoks
              match ptoks with
              | (.act, a) :: _ =>
                (List.range M).any fun v =>
                  alive.getD v false && cpdlEdgeOk fl a u v && !(v.testBit fi)
              | (.univ, _) :: _ =>
                (List.range M).any fun v =>
                  alive.getD v false && cpdlSameUniv fl u v && !(v.testBit fi)
              | (.star, _) :: _ =>
                let mat := mats.getD (progs.idxOf ptoks) []
                (List.range M).any fun v =>
                  alive.getD v false && mat.getD (u * M + v) false && !(v.testBit fi)
              | _ => true
            | _ => true := rfl

end SatCPDLAlgAPI

end Papers.arxiv_2504_01733
