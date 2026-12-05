module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Baumgartner, Temur Kutsia,
   "Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison",
   arXiv:2509.25023, https://arxiv.org/abs/2509.25023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25023.CompletenessPhases
public import Papers.arxiv_2509_25023.RigidSoundness

/-!
# Equivariant Decomposition Plans for `VNAU_R` Completeness

This module provides the equivariant decomposition-plan infrastructure (`PlanR`, `PlanR.Valid`,
`PlanR.buildHedge`, `PlanR.WellTyped`) used to prove completeness of the rigid anti-unification
calculus `VNAU_R` (Section 5 of Baumgartner and Kutsia, `arXiv:2509.25023`).

## Main definitions

- `PlanR`, `PlanR.permAct`, `PlanR.leafCount`, `PlanR.Valid`, `PlanR.buildHedge`,
  `PlanR.WellTyped`.

## Main results

- `PlanR.exists_valid`: every hedge pair admits a valid `VNAU_R` decomposition plan.
- `PlanR.valid_permAct`: equivariance of valid `VNAU_R` plans under any equivariant rigidity
  function `R`.
- `PlanR.buildHedge_permAct`, `PlanR.buildHedge_apply_susp`, `PlanR.valid_wellTyped_and_term`,
  `PlanR.valid_fresh`, `PlanR.buildHedge_alphaEq`.
-/

public section

namespace Papers.arxiv_2509_25023

section RigidCompletenessPlan

variable {Atom Func IVar HVar : Type*}

/-! ### Alignment slicing under `α`-equivalence and strict size decrease -/

private theorem alphaEqHedge_drop [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar} :
    ∀ (n : ℕ) {s₁ s₂ : Hedge Atom Func IVar HVar},
      AlphaEqHedge Δ s₁ s₂ → AlphaEqHedge Δ (s₁.drop n) (s₂.drop n)
  | 0, _, _, h => by simpa using h
  | n + 1, [], [], _ => by simp
  | _ + 1, [], _ :: _, h => by simp at h
  | _ + 1, _ :: _, [], h => by simp at h
  | n + 1, _ :: t₁, _ :: t₂, h => by
    rw [alphaEqHedge_cons_cons] at h
    simpa using alphaEqHedge_drop n h.2

private theorem alphaEqHedge_take [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar} :
    ∀ (n : ℕ) {s₁ s₂ : Hedge Atom Func IVar HVar},
      AlphaEqHedge Δ s₁ s₂ → AlphaEqHedge Δ (s₁.take n) (s₂.take n)
  | 0, _, _, _ => by simp
  | n + 1, [], [], _ => by simp
  | _ + 1, [], _ :: _, h => by simp at h
  | _ + 1, _ :: _, [], h => by simp at h
  | n + 1, r₁ :: t₁, r₂ :: t₂, h => by
    rw [alphaEqHedge_cons_cons] at h
    simpa [alphaEqHedge_cons_cons] using ⟨h.1, alphaEqHedge_take n h.2⟩

private theorem alphaEqHedge_alignPiecesAux [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    (start₁ start₂ : ℕ) (al : List (ℕ × ℕ)) {s₁ s₂ q₁ q₂ : Hedge Atom Func IVar HVar}
    (hs : AlphaEqHedge Δ s₁ s₂) (hq : AlphaEqHedge Δ q₁ q₂) :
    ∀ (k : ℕ) (hk : k < 2 * al.length + 1),
      AlphaEqHedge Δ
        ((alignPiecesAux start₁ start₂ al s₁ q₁)[k]'(by
          rw [alignPiecesAux_length]; exact hk)).1
        ((alignPiecesAux start₁ start₂ al s₂ q₂)[k]'(by
          rw [alignPiecesAux_length]; exact hk)).1 ∧
      AlphaEqHedge Δ
        ((alignPiecesAux start₁ start₂ al s₁ q₁)[k]'(by
          rw [alignPiecesAux_length]; exact hk)).2
        ((alignPiecesAux start₁ start₂ al s₂ q₂)[k]'(by
          rw [alignPiecesAux_length]; exact hk)).2 := by
  induction al generalizing start₁ start₂ with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simpa using ⟨alphaEqHedge_drop start₁ hs, alphaEqHedge_drop start₂ hq⟩
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    intro k hk
    match k with
    | 0 =>
      simpa using ⟨alphaEqHedge_take (i - start₁) (alphaEqHedge_drop start₁ hs),
        alphaEqHedge_take (j - start₂) (alphaEqHedge_drop start₂ hq)⟩
    | 1 =>
      simpa using ⟨alphaEqHedge_take 1 (alphaEqHedge_drop i hs),
        alphaEqHedge_take 1 (alphaEqHedge_drop j hq)⟩
    | k' + 2 =>
      have hk' : k' < 2 * rest.length + 1 := by simp at hk; omega
      simpa using ih (i + 1) (j + 1) k' hk'

public theorem alphaEqHedge_alignPieces [DecidableEq Atom] {Δ : FreshCtx Atom IVar HVar}
    (al : List (ℕ × ℕ)) {s₁ s₂ q₁ q₂ : Hedge Atom Func IVar HVar}
    (hs : AlphaEqHedge Δ s₁ s₂) (hq : AlphaEqHedge Δ q₁ q₂) (k : ℕ)
    (hk : k < 2 * al.length + 1) :
    AlphaEqHedge Δ
      ((alignPieces al s₁ q₁)[k]'(by rw [alignPieces_length]; exact hk)).1
      ((alignPieces al s₂ q₂)[k]'(by rw [alignPieces_length]; exact hk)).1 ∧
    AlphaEqHedge Δ
      ((alignPieces al s₁ q₁)[k]'(by rw [alignPieces_length]; exact hk)).2
      ((alignPieces al s₂ q₂)[k]'(by rw [alignPieces_length]; exact hk)).2 := by
  simpa [alignPieces_eq_aux] using alphaEqHedge_alignPiecesAux 0 0 al hs hq k hk

private theorem sum_funcAbsCountHedge_flatMap {α : Type*}
    (f : α → Hedge Atom Func IVar HVar) (l : List α) :
    (l.map fun x ↦ funcAbsCountHedge (f x)).sum = funcAbsCountHedge (l.flatMap f) := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, funcAbsCountHedge_append, ih]

private theorem sum_length_flatMap {α β : Type*} (f : α → List β) (l : List α) :
    (l.map fun x ↦ (f x).length).sum = (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]

private theorem getElem_le_sum_nat (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    l[k] ≤ l.sum := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have := ih k' hk'
      simp only [List.getElem_cons_succ, List.sum_cons]
      omega

private theorem getElem_add_getElem_le_sum_nat (l : List ℕ) (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    l[i] + l[j] ≤ l.sum := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact (hne rfl).elim
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        have hle := getElem_le_sum_nat rest j' hj'
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
        omega
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < rest.length := by simpa using hi
        have hle := getElem_le_sum_nat rest i' hi'
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
        omega
      | succ j' =>
        have hi' : i' < rest.length := by simpa using hi
        have hj' : j' < rest.length := by simpa using hj
        have hne' : i' ≠ j' := fun h ↦ hne (congrArg Nat.succ h)
        have hle := ih i' j' hi' hj' hne'
        simp only [List.getElem_cons_succ, List.sum_cons]
        omega

private theorem alignPieces_piece_lt {s q : Hedge Atom Func IVar HVar} {al : List (ℕ × ℕ)}
    (hal : IsAlignment (hseq s) (hseq q) al) (hne : al ≠ [])
    (hnsing : ¬ (s.length = 1 ∧ q.length = 1)) (k : ℕ) (hk : k < 2 * al.length + 1) :
    let p := (alignPieces al s q)[k]'(by rw [alignPieces_length]; exact hk)
    funcAbsCountHedge p.1 + funcAbsCountHedge p.2 ≤
      funcAbsCountHedge s + funcAbsCountHedge q ∧
    p.1.length + p.2.length < s.length + q.length := by
  have hval := isAlignment_iff.mp hal
  have hbnd : ∀ r ∈ al, r.1 < s.length ∧ r.2 < q.length := fun r hr ↦ by
    rcases hval.2.2 r hr with ⟨h₁, h₂, _, _⟩
    exact ⟨by simpa using h₁, by simpa using h₂⟩
  have hfs := alignPieces_flatMap_fst al s q hval.1 (fun r hr ↦ (hbnd r hr).1)
  have hfq := alignPieces_flatMap_snd al s q hval.2.1 (fun r hr ↦ (hbnd r hr).2)
  have hfa1 : funcAbsCountHedge ((alignPieces al s q)[k]'(by rw [alignPieces_length]; exact hk)).1 ≤
      funcAbsCountHedge s := by
    conv_rhs => rw [← hfs, ← sum_funcAbsCountHedge_flatMap Prod.fst (alignPieces al s q)]
    have hle := getElem_le_sum_nat ((alignPieces al s q).map fun x ↦ funcAbsCountHedge x.1) k
      (by simp [hk])
    simpa using hle
  have hfa2 : funcAbsCountHedge ((alignPieces al s q)[k]'(by rw [alignPieces_length]; exact hk)).2 ≤
      funcAbsCountHedge q := by
    conv_rhs => rw [← hfq, ← sum_funcAbsCountHedge_flatMap Prod.snd (alignPieces al s q)]
    have hle := getElem_le_sum_nat ((alignPieces al s q).map fun x ↦ funcAbsCountHedge x.2) k
      (by simp [hk])
    simpa using hle
  refine ⟨by omega, ?_⟩
  have hal_pos : 0 < al.length := List.length_pos_iff.mpr hne
  have h0_bnd := hbnd al[0] (List.getElem_mem hal_pos)
  have htot_ge : 3 ≤ s.length + q.length := by omega
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  · have h1_lt : 1 < (alignPieces al s q).length := by rw [alignPieces_length]; omega
    have hk_lt : 2 * m < (alignPieces al s q).length := by rw [alignPieces_length]; exact hk
    have hne1 : 2 * m ≠ 1 := by omega
    have hodd0 := alignPieces_getElem_odd al s q hbnd 0 hal_pos
    have hlen1 := getElem_add_getElem_le_sum_nat
      ((alignPieces al s q).map fun x ↦ x.1.length) (2 * m) 1 (by simpa using hk_lt)
      (by simpa using h1_lt) hne1
    have hlen2 := getElem_add_getElem_le_sum_nat
      ((alignPieces al s q).map fun x ↦ x.2.length) (2 * m) 1 (by simpa using hk_lt)
      (by simpa using h1_lt) hne1
    rw [sum_length_flatMap, hfs] at hlen1
    rw [sum_length_flatMap, hfq] at hlen2
    simp only [List.getElem_map] at hlen1 hlen2
    have hodd1_len : ((alignPieces al s q)[1]'h1_lt).1.length = 1 ∧
        ((alignPieces al s q)[1]'h1_lt).2.length = 1 := by
      simp only [Nat.mul_zero, Nat.zero_add] at hodd0
      simp [hodd0]
    omega
  · have hm : m < al.length := by omega
    have hodd := alignPieces_getElem_odd al s q hbnd m hm
    simp only [hodd, List.length_singleton]
    omega

/-! ### `VNAU_R` decomposition plans (`PlanR`) -/

/-- An explicit equivariant decomposition plan for `VNAU_R`, mirroring rules `Tri-T`, `Tri-H`,
`Dec-T`, `Dec-R`, `Abs-T`, `Sol-T`, and `Sol-R`. -/
public inductive PlanR (Atom Func : Type*) : Type _
  | triT (a : Atom)
  | triH
  | decT (f : Func) (sub : PlanR Atom Func)
  | decR (al : List (ℕ × ℕ)) (subs : List (PlanR Atom Func))
  | absT (c : Atom) (sub : PlanR Atom Func)
  | solT
  | solR

mutual
  /-- Structural size of a `PlanR`, used for well-founded induction. -/
  public def PlanR.size : PlanR Atom Func → ℕ
    | .triT _ => 1
    | .triH => 1
    | .decT _ sub => sub.size + 1
    | .decR _ subs => PlanR.sizeList subs + 1
    | .absT _ sub => sub.size + 1
    | .solT => 1
    | .solR => 1

  /-- Structural size of a list of `PlanR`s. -/
  public def PlanR.sizeList : List (PlanR Atom Func) → ℕ
    | [] => 1
    | p :: ps => p.size + PlanR.sizeList ps + 1
end

@[simp] public theorem PlanR.size_triT (a : Atom) :
    (PlanR.triT (Func := Func) a).size = 1 := by rw [PlanR.size]
@[simp] public theorem PlanR.size_triH :
    (PlanR.triH (Atom := Atom) (Func := Func)).size = 1 := by rw [PlanR.size]
@[simp] public theorem PlanR.size_decT (f : Func) (sub : PlanR Atom Func) :
    (PlanR.decT f sub).size = sub.size + 1 := by rw [PlanR.size]
@[simp] public theorem PlanR.size_decR (al : List (ℕ × ℕ)) (subs : List (PlanR Atom Func)) :
    (PlanR.decR al subs).size = PlanR.sizeList subs + 1 := by rw [PlanR.size]
@[simp] public theorem PlanR.size_absT (c : Atom) (sub : PlanR Atom Func) :
    (PlanR.absT c sub).size = sub.size + 1 := by rw [PlanR.size]
@[simp] public theorem PlanR.size_solT :
    (PlanR.solT (Atom := Atom) (Func := Func)).size = 1 := by rw [PlanR.size]
@[simp] public theorem PlanR.size_solR :
    (PlanR.solR (Atom := Atom) (Func := Func)).size = 1 := by rw [PlanR.size]
@[simp] public theorem PlanR.sizeList_nil :
    PlanR.sizeList ([] : List (PlanR Atom Func)) = 1 := by rw [PlanR.sizeList]
@[simp] public theorem PlanR.sizeList_cons (p : PlanR Atom Func) (ps : List (PlanR Atom Func)) :
    PlanR.sizeList (p :: ps) = p.size + PlanR.sizeList ps + 1 := by rw [PlanR.sizeList]

mutual
  /-- Action of an atom permutation on a `PlanR` (renaming `Tri-T` and `Abs-T` atoms). -/
  public def PlanR.permAct (ρ : AtomPerm Atom) : PlanR Atom Func → PlanR Atom Func
    | .triT a => .triT (AtomPerm.apply ρ a)
    | .triH => .triH
    | .decT f sub => .decT f (sub.permAct ρ)
    | .decR al subs => .decR al (PlanR.permActList ρ subs)
    | .absT c sub => .absT (AtomPerm.apply ρ c) (sub.permAct ρ)
    | .solT => .solT
    | .solR => .solR

  /-- Pointwise action of an atom permutation on a list of `PlanR`s. -/
  public def PlanR.permActList (ρ : AtomPerm Atom) :
      List (PlanR Atom Func) → List (PlanR Atom Func)
    | [] => []
    | p :: ps => p.permAct ρ :: PlanR.permActList ρ ps
end

public theorem PlanR.permActList_eq_map (ρ : AtomPerm Atom) (ps : List (PlanR Atom Func)) :
    PlanR.permActList ρ ps = ps.map (PlanR.permAct ρ) := by
  induction ps with
  | nil => rw [PlanR.permActList]; rfl
  | cons p ps ih => rw [PlanR.permActList, List.map_cons, ih]

@[simp] public theorem PlanR.permAct_triT (ρ : AtomPerm Atom) (a : Atom) :
    (PlanR.triT (Func := Func) a).permAct ρ = .triT (AtomPerm.apply ρ a) := by rw [PlanR.permAct]
@[simp] public theorem PlanR.permAct_triH (ρ : AtomPerm Atom) :
    (PlanR.triH (Atom := Atom) (Func := Func)).permAct ρ = .triH := by rw [PlanR.permAct]
@[simp] public theorem PlanR.permAct_decT (ρ : AtomPerm Atom) (f : Func) (sub : PlanR Atom Func) :
    (PlanR.decT f sub).permAct ρ = .decT f (sub.permAct ρ) := by rw [PlanR.permAct]
@[simp] public theorem PlanR.permAct_decR (ρ : AtomPerm Atom) (al : List (ℕ × ℕ))
    (subs : List (PlanR Atom Func)) :
    (PlanR.decR al subs).permAct ρ = .decR al (subs.map (PlanR.permAct ρ)) := by
  rw [PlanR.permAct, PlanR.permActList_eq_map]
@[simp] public theorem PlanR.permAct_absT (ρ : AtomPerm Atom) (c : Atom) (sub : PlanR Atom Func) :
    (PlanR.absT c sub).permAct ρ = .absT (AtomPerm.apply ρ c) (sub.permAct ρ) := by
  rw [PlanR.permAct]
@[simp] public theorem PlanR.permAct_solT (ρ : AtomPerm Atom) :
    (PlanR.solT (Atom := Atom) (Func := Func)).permAct ρ = .solT := by rw [PlanR.permAct]
@[simp] public theorem PlanR.permAct_solR (ρ : AtomPerm Atom) :
    (PlanR.solR (Atom := Atom) (Func := Func)).permAct ρ = .solR := by rw [PlanR.permAct]

mutual
  /-- Number of solving leaves (`Sol-T` and `Sol-R`) in a `PlanR`. -/
  public def PlanR.leafCount : PlanR Atom Func → ℕ
    | .triT _ => 0
    | .triH => 0
    | .decT _ sub => sub.leafCount
    | .decR _ subs => PlanR.leafCountList subs
    | .absT _ sub => sub.leafCount
    | .solT => 1
    | .solR => 1

  /-- Total number of solving leaves in a list of `PlanR`s. -/
  public def PlanR.leafCountList : List (PlanR Atom Func) → ℕ
    | [] => 0
    | p :: ps => p.leafCount + PlanR.leafCountList ps
end

public theorem PlanR.leafCountList_eq_sum (ps : List (PlanR Atom Func)) :
    PlanR.leafCountList ps = (ps.map PlanR.leafCount).sum := by
  induction ps with
  | nil => rw [PlanR.leafCountList]; rfl
  | cons p ps ih => rw [PlanR.leafCountList, List.map_cons, List.sum_cons, ih]

@[simp] public theorem PlanR.leafCount_triT (a : Atom) :
    (PlanR.triT (Func := Func) a).leafCount = 0 := by rw [PlanR.leafCount]
@[simp] public theorem PlanR.leafCount_triH :
    (PlanR.triH (Atom := Atom) (Func := Func)).leafCount = 0 := by rw [PlanR.leafCount]
@[simp] public theorem PlanR.leafCount_decT (f : Func) (sub : PlanR Atom Func) :
    (PlanR.decT f sub).leafCount = sub.leafCount := by rw [PlanR.leafCount]
@[simp] public theorem PlanR.leafCount_decR (al : List (ℕ × ℕ)) (subs : List (PlanR Atom Func)) :
    (PlanR.decR al subs).leafCount = (subs.map PlanR.leafCount).sum := by
  rw [PlanR.leafCount, PlanR.leafCountList_eq_sum]
@[simp] public theorem PlanR.leafCount_absT (c : Atom) (sub : PlanR Atom Func) :
    (PlanR.absT c sub).leafCount = sub.leafCount := by rw [PlanR.leafCount]
@[simp] public theorem PlanR.leafCount_solT :
    (PlanR.solT (Atom := Atom) (Func := Func)).leafCount = 1 := by rw [PlanR.leafCount]
@[simp] public theorem PlanR.leafCount_solR :
    (PlanR.solR (Atom := Atom) (Func := Func)).leafCount = 1 := by rw [PlanR.leafCount]

public theorem PlanR.leafCount_permAct (ρ : AtomPerm Atom) (p : PlanR Atom Func) :
    (p.permAct ρ).leafCount = p.leafCount := by
  have hall : ∀ n : ℕ,
      (∀ q : PlanR Atom Func, q.size ≤ n → (q.permAct ρ).leafCount = q.leafCount) ∧
      (∀ qs : List (PlanR Atom Func), PlanR.sizeList qs ≤ n →
        ((qs.map (PlanR.permAct ρ)).map PlanR.leafCount).sum =
          (qs.map PlanR.leafCount).sum) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun q hq ↦ by cases q <;> simp at hq, fun qs hqs ↦ by cases qs <;> simp at hqs⟩
    | succ m ih =>
      refine ⟨fun q hq ↦ ?_, fun qs hqs ↦ ?_⟩
      · cases q with
        | triT _ | triH | solT | solR => simp
        | decT _ sub => simp [ih.1 sub (by simp at hq; omega)]
        | decR _ subs =>
          rw [PlanR.permAct_decR, PlanR.leafCount_decR, PlanR.leafCount_decR]
          exact ih.2 subs (by simp at hq; omega)
        | absT _ sub => simp [ih.1 sub (by simp at hq; omega)]
      · cases qs with
        | nil => simp
        | cons q rest =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih.1 q (by simp at hqs; omega), ih.2 rest (by simp at hqs; omega)]
  exact (hall p.size).1 p le_rfl

/-- Validity of a `PlanR` on a hedge pair `(s, q)` relative to `(A, R, Δ)`, tracking the exact
left-to-right list of leaf pairs sent to the store `S` by `Sol-T` and `Sol-R`. -/
public inductive PlanR.Valid [DecidableEq Atom]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar)
    (Δ : FreshCtx Atom IVar HVar) :
    PlanR Atom Func → Hedge Atom Func IVar HVar → Hedge Atom Func IVar HVar →
    List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar) → Prop
  | triT (a : Atom) :
      PlanR.Valid A R Δ (.triT a) [.term (.atom a)] [.term (.atom a)] []
  | triH :
      PlanR.Valid A R Δ .triH [] [] []
  | decT (f : Func) (s q : Hedge Atom Func IVar HVar) (sub : PlanR Atom Func)
      (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)) :
      PlanR.Valid A R Δ sub s q ls →
      PlanR.Valid A R Δ (.decT f sub) [.term (.app f s)] [.term (.app f q)] ls
  | decR (s q : Hedge Atom Func IVar HVar) (al : List (ℕ × ℕ))
      (subs : List (PlanR Atom Func))
      (lss : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))) :
      ¬ (s.length = 1 ∧ q.length = 1) →
      al ∈ R.aligns (hseq s) (hseq q) →
      al ≠ [] →
      (hlen : subs.length = 2 * al.length + 1) →
      (hlss : lss.length = 2 * al.length + 1) →
      (∀ (k : ℕ) (hk : k < 2 * al.length + 1),
        PlanR.Valid A R Δ (subs[k]'(by omega))
          ((alignPieces al s q)[k]'(by rw [alignPieces_length]; exact hk)).1
          ((alignPieces al s q)[k]'(by rw [alignPieces_length]; exact hk)).2
          (lss[k]'(by omega))) →
      PlanR.Valid A R Δ (.decR al subs) s q (lss.flatMap id)
  | absT (a b c : Atom) (t₁ t₂ : Term Atom Func IVar HVar) (sub : PlanR Atom Func)
      (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)) :
      c ∈ A → FreshTerm Δ c (.abs a t₁) → FreshTerm Δ c (.abs b t₂) →
      PlanR.Valid A R Δ sub
        [.term (permActTerm (AtomPerm.swap c a) t₁)]
        [.term (permActTerm (AtomPerm.swap c b) t₂)] ls →
      PlanR.Valid A R Δ (.absT c sub) [.term (.abs a t₁)] [.term (.abs b t₂)] ls
  | solT (r₁ r₂ : HedgeElem Atom HVar (Term Atom Func IVar HVar)) :
      SolTCond A Δ r₁ r₂ →
      PlanR.Valid A R Δ .solT [r₁] [r₂] [([r₁], [r₂])]
  | solR (s q : Hedge Atom Func IVar HVar) :
      SolRCond R s q →
      PlanR.Valid A R Δ .solR s q [(s, q)]

public theorem PlanR.Valid.length_eq [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    {p : PlanR Atom Func} {s q : Hedge Atom Func IVar HVar}
    {ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
    (hv : PlanR.Valid A R Δ p s q ls) : ls.length = p.leafCount := by
  induction hv with
  | triT _ | triH | solT _ _ _ | solR _ _ _ => rfl
  | decT _ _ _ _ _ _ ih | absT _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | decR _ _ al subs lss _ _ _ hlen hlss _ ih =>
    rw [PlanR.leafCount_decR, List.length_flatMap]
    congr 1
    apply List.ext_getElem (by simp [hlen, hlss])
    intro k h1 h2
    have hk : k < 2 * al.length + 1 := by simp only [List.length_map, hlss] at h1; exact h1
    simpa using ih k hk

/-- Every pair of hedges admits a valid `VNAU_R` decomposition plan. -/
public theorem PlanR.exists_valid [DecidableEq Atom]
    (A : Finset Atom) (R : RigidityFn Atom Func IVar HVar) (Δ : FreshCtx Atom IVar HVar)
    (s q : Hedge Atom Func IVar HVar) :
    ∃ (p : PlanR Atom Func)
      (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)),
      PlanR.Valid A R Δ p s q ls := by
  classical
  let μ : Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar → ℕ ×ₗ ℕ :=
    fun pr ↦ toLex (funcAbsCountHedge pr.1 + funcAbsCountHedge pr.2, pr.1.length + pr.2.length)
  have hwf : WellFounded (InvImage (· < ·) μ) := InvImage.wf μ wellFounded_lt
  have hmain : ∀ pr : Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar,
      ∃ p ls, PlanR.Valid A R Δ p pr.1 pr.2 ls := by
    intro pr
    induction pr using hwf.induction with
    | h pr ih =>
      rcases pr with ⟨s, q⟩
      by_cases hemp : s = [] ∧ q = []
      · rcases hemp with ⟨rfl, rfl⟩
        exact ⟨.triH, [], PlanR.Valid.triH⟩
      · by_cases hsing : s.length = 1 ∧ q.length = 1
        · rcases s with _ | ⟨r₁, s'⟩; · simp at hsing
          rcases q with _ | ⟨r₂, q'⟩; · simp at hsing
          have hs' : s' = [] := by simpa using hsing.1
          have hq' : q' = [] := by simpa using hsing.2
          subst hs'; subst hq'
          cases r₁ with
          | hvar π₁ X₁ =>
            refine ⟨.solT, [([.hvar π₁ X₁], [r₂])], PlanR.Valid.solT _ _ ?_⟩
            rw [solTCond_iff]
            cases r₂ with
            | hvar _ _ => exact Or.inl ⟨trivial, trivial⟩
            | term t₂ =>
              cases t₂ with
              | ivar _ _ => exact Or.inl ⟨trivial, trivial⟩
              | atom _ | abs _ _ | app _ _ => exact Or.inr (Or.inl (by simp))
          | term t₁ =>
            cases r₂ with
            | hvar π₂ X₂ =>
              refine ⟨.solT, [([.term t₁], [.hvar π₂ X₂])], PlanR.Valid.solT _ _ ?_⟩
              rw [solTCond_iff]
              cases t₁ with
              | ivar _ _ => exact Or.inl ⟨trivial, trivial⟩
              | atom _ | abs _ _ | app _ _ => exact Or.inr (Or.inl (by simp))
            | term t₂ =>
              cases t₁ with
              | ivar π₁ x₁ =>
                refine ⟨.solT, [([.term (.ivar π₁ x₁)], [.term t₂])], PlanR.Valid.solT _ _ ?_⟩
                rw [solTCond_iff]
                cases t₂ with
                | ivar _ _ => exact Or.inl ⟨trivial, trivial⟩
                | atom _ | abs _ _ | app _ _ =>
                  exact Or.inr (Or.inl (by simp))
              | atom a₁ =>
                cases ht₂ : t₂ with
                | atom a₂ =>
                  by_cases ha : a₁ = a₂
                  · subst ha; exact ⟨.triT a₁, [], PlanR.Valid.triT a₁⟩
                  · exact ⟨.solT, [([.term (.atom a₁)], [.term (.atom a₂)])],
                      PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                        simp [ha]))))⟩
                | ivar π₂ x₂ =>
                  exact ⟨.solT, [([.term (.atom a₁)], [.term (.ivar π₂ x₂)])],
                    PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                      simp))))⟩
                | abs a₂ u₂ =>
                  exact ⟨.solT, [([.term (.atom a₁)], [.term (.abs a₂ u₂)])],
                    PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                      simp))))⟩
                | app f₂ q₁ =>
                  exact ⟨.solT, [([.term (.atom a₁)], [.term (.app f₂ q₁)])],
                    PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                      simp))))⟩
              | app f₁ s₁ =>
                cases t₂ with
                | app f₂ q₁ =>
                  by_cases hf : f₁ = f₂
                  · subst hf
                    have hlt : InvImage (· < ·) μ (s₁, q₁)
                        ([.term (.app f₁ s₁)], [.term (.app f₁ q₁)]) := by
                      change μ (s₁, q₁) < μ ([.term (.app f₁ s₁)], [.term (.app f₁ q₁)])
                      simp only [μ, Prod.Lex.toLex_lt_toLex]
                      left; simp; omega
                    rcases ih (s₁, q₁) hlt with ⟨sub, ls, hsub⟩
                    exact ⟨.decT f₁ sub, ls, PlanR.Valid.decT f₁ s₁ q₁ sub ls hsub⟩
                  · exact ⟨.solT, [([.term (.app f₁ s₁)], [.term (.app f₂ q₁)])],
                      PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                        simp [hf]))))⟩
                | atom a₂ =>
                  exact ⟨.solT, [([.term (.app f₁ s₁)], [.term (.atom a₂)])],
                    PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                      simp))))⟩
                | ivar π₂ x₂ =>
                  exact ⟨.solT, [([.term (.app f₁ s₁)], [.term (.ivar π₂ x₂)])],
                    PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                      simp))))⟩
                | abs a₂ u₂ =>
                  exact ⟨.solT, [([.term (.app f₁ s₁)], [.term (.abs a₂ u₂)])],
                    PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                      simp))))⟩
              | abs a₁ u₁ =>
                cases t₂ with
                | abs a₂ u₂ =>
                  by_cases hc : ∃ c ∈ A, FreshTerm Δ c (.abs a₁ u₁) ∧ FreshTerm Δ c (.abs a₂ u₂)
                  · rcases hc with ⟨c, hcA, hfc₁, hfc₂⟩
                    have hlt : InvImage (· < ·) μ
                        ([.term (permActTerm (AtomPerm.swap c a₁) u₁)],
                         [.term (permActTerm (AtomPerm.swap c a₂) u₂)])
                        ([.term (.abs a₁ u₁)], [.term (.abs a₂ u₂)]) := by
                      change μ _ < μ _
                      simp only [μ, Prod.Lex.toLex_lt_toLex]
                      left; simp; omega
                    rcases ih _ hlt with ⟨sub, ls, hsub⟩
                    exact ⟨.absT c sub, ls,
                      PlanR.Valid.absT a₁ a₂ c u₁ u₂ sub ls hcA hfc₁ hfc₂ hsub⟩
                  · push Not at hc
                    exact ⟨.solT, [([.term (.abs a₁ u₁)], [.term (.abs a₂ u₂)])],
                      PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inr
                        ⟨a₁, u₁, a₂, u₂, rfl, rfl, fun c hcA ⟨h1, h2⟩ ↦ hc c hcA h1 h2⟩)))⟩
                | atom a₂ =>
                  exact ⟨.solT, [([.term (.abs a₁ u₁)], [.term (.atom a₂)])],
                    PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                      simp))))⟩
                | ivar π₂ x₂ =>
                  exact ⟨.solT, [([.term (.abs a₁ u₁)], [.term (.ivar π₂ x₂)])],
                    PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                      simp))))⟩
                | app f₂ q₁ =>
                  exact ⟨.solT, [([.term (.abs a₁ u₁)], [.term (.app f₂ q₁)])],
                    PlanR.Valid.solT _ _ (solTCond_iff.mpr (Or.inr (Or.inl (by
                      simp))))⟩
        · by_cases hal_ex : ∃ al ∈ R.aligns (hseq s) (hseq q), al ≠ []
          · rcases hal_ex with ⟨al, hal_mem, hne⟩
            have hval := R.valid (hseq s) (hseq q) al hal_mem
            have hsub_ex : ∀ k : Fin (2 * al.length + 1),
                ∃ (p : PlanR Atom Func)
                  (ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)),
                  PlanR.Valid A R Δ p
                    ((alignPieces al s q)[k.1]'(by rw [alignPieces_length]; exact k.2)).1
                    ((alignPieces al s q)[k.1]'(by rw [alignPieces_length]; exact k.2)).2 ls := by
              intro k
              have hlt_pr := alignPieces_piece_lt hval hne hsing k.1 k.2
              have hlt : InvImage (· < ·) μ
                  ((alignPieces al s q)[k.1]'(by rw [alignPieces_length]; exact k.2)) (s, q) := by
                change μ _ < μ _
                simp only [μ, Prod.Lex.toLex_lt_toLex]
                by_cases hlt1 :
                    funcAbsCountHedge ((alignPieces al s q)[k.1]'(by
                      rw [alignPieces_length]; exact k.2)).1 +
                    funcAbsCountHedge ((alignPieces al s q)[k.1]'(by
                      rw [alignPieces_length]; exact k.2)).2 <
                    funcAbsCountHedge s + funcAbsCountHedge q
                · exact Or.inl hlt1
                · exact Or.inr ⟨by omega, hlt_pr.2⟩
              exact ih _ hlt
            let subs : List (PlanR Atom Func) :=
              (List.finRange (2 * al.length + 1)).map fun k ↦ Classical.choose (hsub_ex k)
            let lss : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)) :=
              (List.finRange (2 * al.length + 1)).map fun k ↦
                Classical.choose (Classical.choose_spec (hsub_ex k))
            refine ⟨.decR al subs, lss.flatMap id,
              PlanR.Valid.decR s q al subs lss hsing hal_mem hne
                (by simp [subs]) (by simp [lss]) (fun k hk ↦ ?_)⟩
            simpa [subs, lss] using
              Classical.choose_spec (Classical.choose_spec (hsub_ex ⟨k, hk⟩))
          · push Not at hal_ex
            exact ⟨.solR, [(s, q)], PlanR.Valid.solR s q (solRCond_iff.mpr ⟨hemp, hsing, hal_ex⟩)⟩
  exact hmain (s, q)

/-- Equivariance of valid `VNAU_R` plans modulo `≈_Δ` under an equivariant rigidity function `R`. -/
public theorem PlanR.valid_permAct [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    (heqR : IsEquivariantRigidity R) {ρ : AtomPerm Atom} (hρ : AtomPerm.IsBasedOn A ρ)
    {p : PlanR Atom Func} {s q : Hedge Atom Func IVar HVar}
    {ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
    (hv : PlanR.Valid A R Δ p s q ls) :
    ∀ {s' q' : Hedge Atom Func IVar HVar},
      AlphaEqHedge Δ (permActHedge ρ s) s' → AlphaEqHedge Δ (permActHedge ρ q) q' →
      ∃ (ls' : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
        (hlen' : ls'.length = ls.length),
        PlanR.Valid A R Δ (p.permAct ρ) s' q' ls' ∧
        ∀ k (hk : k < ls.length),
          AlphaEqHedge Δ (permActHedge ρ ls[k].1) (ls'[k]'(by omega)).1 ∧
          AlphaEqHedge Δ (permActHedge ρ ls[k].2) (ls'[k]'(by omega)).2 := by
  induction hv with
  | triT a =>
    intro s' q' h1 h2
    rcases s' with _ | ⟨r₁, s₁⟩; · simp at h1
    rcases q' with _ | ⟨r₂, q₁⟩; · simp at h2
    rw [permActHedge_cons, permActHedge_nil, permActElem_term, permActTerm_atom,
      alphaEqHedge_cons_cons] at h1 h2
    have hs₁ : s₁ = [] := by simpa using (alphaEqHedge_length h1.2).symm
    have hq₁ : q₁ = [] := by simpa using (alphaEqHedge_length h2.2).symm
    subst hs₁; subst hq₁
    cases r₁ with
    | hvar _ _ => simp at h1
    | term t₁ =>
      cases r₂ with
      | hvar _ _ => simp at h2
      | term t₂ =>
        rw [alphaEqElem_term_term] at h1 h2
        have ht₁ := alphaEqTerm_eq_atom h1.1
        have ht₂ := alphaEqTerm_eq_atom h2.1
        subst ht₁; subst ht₂
        exact ⟨[], rfl, PlanR.Valid.triT _, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | triH =>
    intro s' q' h1 h2
    have hs' : s' = [] := by simpa using (alphaEqHedge_length h1).symm
    have hq' : q' = [] := by simpa using (alphaEqHedge_length h2).symm
    subst hs'; subst hq'
    exact ⟨[], rfl, PlanR.Valid.triH, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | decT f s q sub ls _ ih =>
    intro s' q' h1 h2
    rcases s' with _ | ⟨r₁, s₁⟩; · simp at h1
    rcases q' with _ | ⟨r₂, q₁⟩; · simp at h2
    rw [permActHedge_cons, permActHedge_nil, permActElem_term, permActTerm_app,
      alphaEqHedge_cons_cons] at h1 h2
    have hs₁ : s₁ = [] := by simpa using (alphaEqHedge_length h1.2).symm
    have hq₁ : q₁ = [] := by simpa using (alphaEqHedge_length h2.2).symm
    subst hs₁; subst hq₁
    cases r₁ with
    | hvar _ _ => simp at h1
    | term t₁ =>
      cases r₂ with
      | hvar _ _ => simp at h2
      | term t₂ =>
        rw [alphaEqElem_term_term] at h1 h2
        rcases alphaEqTerm_eq_app h1.1 with ⟨s₀', rfl, hs₀⟩
        rcases alphaEqTerm_eq_app h2.1 with ⟨q₀', rfl, hq₀⟩
        rcases ih hs₀ hq₀ with ⟨ls', hlen', hv', hpt'⟩
        exact ⟨ls', hlen', PlanR.Valid.decT f s₀' q₀' (sub.permAct ρ) ls' hv', hpt'⟩
  | decR s q al subs lss hnsing hal hne hlen hlss _ ih =>
    intro s' q' h1 h2
    have hlen_s : s'.length = s.length := by simpa using (alphaEqHedge_length h1).symm
    have hlen_q : q'.length = q.length := by simpa using (alphaEqHedge_length h2).symm
    have hnsing' : ¬ (s'.length = 1 ∧ q'.length = 1) := by omega
    have hal' : al ∈ R.aligns (hseq s') (hseq q') := by
      rw [← hseq_eq_of_alphaEq h1, ← hseq_eq_of_alphaEq h2, hseq_permActHedge, hseq_permActHedge,
        (isEquivariantRigidity_iff.mp heqR) ρ (hseq s) (hseq q)]
      exact hal
    have hpiece : ∀ k : Fin (2 * al.length + 1),
        ∃ (ls' : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar))
          (hlk : ls'.length = (lss[k.1]'(by omega)).length),
          PlanR.Valid A R Δ ((subs[k.1]'(by omega)).permAct ρ)
            ((alignPieces al s' q')[k.1]'(by rw [alignPieces_length]; exact k.2)).1
            ((alignPieces al s' q')[k.1]'(by rw [alignPieces_length]; exact k.2)).2 ls' ∧
          ∀ j (hj : j < (lss[k.1]'(by omega)).length),
            AlphaEqHedge Δ (permActHedge ρ (lss[k.1]'(by omega))[j].1) (ls'[j]'(by omega)).1 ∧
            AlphaEqHedge Δ (permActHedge ρ (lss[k.1]'(by omega))[j].2) (ls'[j]'(by omega)).2 := by
      intro k
      have hpr := alphaEqHedge_alignPieces al h1 h2 k.1 k.2
      have hget_p : ∀ {l₁ l₂ : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
          (_ : l₁ = l₂) (i : ℕ) (hi1 : i < l₁.length) (hi2 : i < l₂.length),
          l₁[i]'hi1 = l₂[i]'hi2 := by
        rintro _ _ rfl _ _ _; rfl
      have hm := hget_p (alignPieces_permActHedge ρ al s q) k.1
        (by rw [alignPieces_length]; exact k.2)
        (by rw [List.length_map, alignPieces_length]; exact k.2)
      rw [hm, List.getElem_map] at hpr
      exact ih k.1 k.2 hpr.1 hpr.2
    let lss' : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)) :=
      (List.finRange (2 * al.length + 1)).map fun k ↦ Classical.choose (hpiece k)
    have hlen_k : ∀ k (hk : k < 2 * al.length + 1),
        (lss'[k]'(by simp [lss', hk])).length = (lss[k]'(by omega)).length := fun k hk ↦ by
      simpa [lss'] using (Classical.choose_spec (hpiece ⟨k, hk⟩)).choose
    have hlen_flat : (lss'.flatMap id).length = (lss.flatMap id).length := by
      rw [List.length_flatMap, List.length_flatMap]
      congr 1
      apply List.ext_getElem (by simp [lss', hlss])
      intro k h1k h2k
      have hk : k < 2 * al.length + 1 := by
        simp only [List.length_map, List.length_finRange, lss'] at h1k; exact h1k
      simpa using hlen_k k hk
    refine ⟨lss'.flatMap id, hlen_flat, ?_, ?_⟩
    · rw [PlanR.permAct_decR]
      refine PlanR.Valid.decR s' q' al (subs.map (PlanR.permAct ρ)) lss' hnsing' hal' hne
        (by simp [hlen]) (by simp [lss']) (fun k hk ↦ ?_)
      simpa [lss'] using (Classical.choose_spec (hpiece ⟨k, hk⟩)).choose_spec.1
    · have hpt_aux : ∀ (as bs : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
          (hl : as.length = bs.length),
          (∀ i (hi : i < as.length),
            ∃ (hlij : as[i].length = (bs[i]'(by omega)).length),
            ∀ j (hj : j < as[i].length),
              AlphaEqHedge Δ (permActHedge ρ as[i][j].1)
                ((bs[i]'(by omega))[j]'(by omega)).1 ∧
              AlphaEqHedge Δ (permActHedge ρ as[i][j].2)
                ((bs[i]'(by omega))[j]'(by omega)).2) →
          ∀ (k : ℕ) (hk : k < (as.flatMap id).length)
            (hk' : k < (bs.flatMap id).length),
            AlphaEqHedge Δ (permActHedge ρ (as.flatMap id)[k].1) (bs.flatMap id)[k].1 ∧
            AlphaEqHedge Δ (permActHedge ρ (as.flatMap id)[k].2) (bs.flatMap id)[k].2 := by
        intro as
        induction as with
        | nil => intro _ _ _ _ hk _; simp at hk
        | cons a atail iha =>
          intro bs hl hstep k hk hk'
          rcases bs with _ | ⟨b, btail⟩; · simp at hl
          rcases hstep 0 (by simp) with ⟨hl0, h0⟩
          simp only [List.getElem_cons_zero] at hl0 h0
          simp only [List.flatMap_cons, id_eq] at hk hk' ⊢
          by_cases hka : k < a.length
          · have hkb : k < b.length := by omega
            rw [List.getElem_append_left hka, List.getElem_append_left hkb]
            exact h0 k hka
          · have hge1 : a.length ≤ k := Nat.le_of_not_lt hka
            have hge2 : b.length ≤ k := by omega
            rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
            have h1 : k - a.length < (atail.flatMap id).length := by
              rw [List.length_append] at hk; omega
            have h2 : k - b.length < (btail.flatMap id).length := by
              rw [List.length_append] at hk'; omega
            have hsub_eq : k - b.length = k - a.length := by omega
            simp only [hsub_eq]
            exact iha btail (by simpa using hl)
              (fun i hi ↦ hstep (i + 1) (Nat.add_lt_add_right hi 1)) (k - a.length) h1
              (by omega)
      intro k hk
      exact hpt_aux lss lss' (by simp [lss', hlss]) (fun i hi ↦ by
        have hi' : i < 2 * al.length + 1 := by omega
        refine ⟨(hlen_k i hi').symm, fun j hj ↦ ?_⟩
        simpa [lss'] using (Classical.choose_spec (hpiece ⟨i, hi'⟩)).choose_spec.2 j hj)
        k hk (by omega)
  | absT a b c t₁ t₂ sub ls hcA hfc₁ hfc₂ _ ih =>
    intro s' q' h1 h2
    rcases s' with _ | ⟨r₁, s₁⟩; · simp at h1
    rcases q' with _ | ⟨r₂, q₁⟩; · simp at h2
    rw [permActHedge_cons, permActHedge_nil, permActElem_term, permActTerm_abs,
      alphaEqHedge_cons_cons] at h1 h2
    have hs₁ : s₁ = [] := by simpa using (alphaEqHedge_length h1.2).symm
    have hq₁ : q₁ = [] := by simpa using (alphaEqHedge_length h2.2).symm
    subst hs₁; subst hq₁
    cases r₁ with
    | hvar _ _ => simp at h1
    | term u₁ =>
      cases r₂ with
      | hvar _ _ => simp at h2
      | term u₂ =>
        rw [alphaEqElem_term_term] at h1 h2
        rcases alphaEqTerm_eq_abs h1.1 with ⟨a', t₁', rfl, _, _⟩
        rcases alphaEqTerm_eq_abs h2.1 with ⟨b', t₂', rfl, _, _⟩
        have hb1 := alphaEqTerm_abs_body_perm hfc₁ (by simpa [permActTerm_abs] using h1.1)
        have hb2 := alphaEqTerm_abs_body_perm hfc₂ (by simpa [permActTerm_abs] using h2.1)
        rcases ih
          (s' := [.term (permActTerm (AtomPerm.swap (AtomPerm.apply ρ c) a') t₁')])
          (q' := [.term (permActTerm (AtomPerm.swap (AtomPerm.apply ρ c) b') t₂')])
          (by simpa using hb1) (by simpa using hb2) with ⟨ls', hlen', hv', hpt'⟩
        have hc'A : AtomPerm.apply ρ c ∈ A := atomPerm_apply_mem_of_isBasedOn hρ hcA
        have hfc₁' : FreshTerm Δ (AtomPerm.apply ρ c) (.abs a' t₁') :=
          (freshTerm_iff_of_alphaEq (by simpa [permActTerm_abs] using h1.1) _).mp
            ((freshTerm_permAct Δ ρ c (.abs a t₁)).mpr hfc₁)
        have hfc₂' : FreshTerm Δ (AtomPerm.apply ρ c) (.abs b' t₂') :=
          (freshTerm_iff_of_alphaEq (by simpa [permActTerm_abs] using h2.1) _).mp
            ((freshTerm_permAct Δ ρ c (.abs b t₂)).mpr hfc₂)
        exact ⟨ls', hlen', PlanR.Valid.absT a' b' (AtomPerm.apply ρ c) t₁' t₂' (sub.permAct ρ) ls'
          hc'A hfc₁' hfc₂' hv', hpt'⟩
  | solT r₁ r₂ hcond =>
    intro s' q' h1 h2
    rcases s' with _ | ⟨r₁', s₁⟩; · simp at h1
    rcases q' with _ | ⟨r₂', q₁⟩; · simp at h2
    rw [permActHedge_cons, permActHedge_nil, alphaEqHedge_cons_cons] at h1 h2
    have hs₁ : s₁ = [] := by simpa using (alphaEqHedge_length h1.2).symm
    have hq₁ : q₁ = [] := by simpa using (alphaEqHedge_length h2.2).symm
    subst hs₁; subst hq₁
    refine ⟨[([r₁'], [r₂'])], rfl,
      PlanR.Valid.solT r₁' r₂' (solTCond_permAct hρ h1.1 h2.1 hcond), ?_⟩
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simpa [alphaEqHedge_cons_cons] using ⟨h1.1, h2.1⟩
  | solR s q hcond =>
    intro s' q' h1 h2
    rcases solRCond_iff.mp hcond with ⟨hne_nil, hnsing, hemp⟩
    have hlen_s : s'.length = s.length := by simpa using (alphaEqHedge_length h1).symm
    have hlen_q : q'.length = q.length := by simpa using (alphaEqHedge_length h2).symm
    have hcond' : SolRCond R s' q' := by
      rw [solRCond_iff]
      refine ⟨fun ⟨hs', hq'⟩ ↦ hne_nil
          ⟨List.eq_nil_of_length_eq_zero (by simp [hs'] at hlen_s; omega),
           List.eq_nil_of_length_eq_zero (by simp [hq'] at hlen_q; omega)⟩,
        by omega, fun al hal ↦ ?_⟩
      rw [← hseq_eq_of_alphaEq h1, ← hseq_eq_of_alphaEq h2, hseq_permActHedge, hseq_permActHedge,
        (isEquivariantRigidity_iff.mp heqR) ρ (hseq s) (hseq q)] at hal
      exact hemp al hal
    refine ⟨[(s', q')], rfl, PlanR.Valid.solR s' q' hcond', ?_⟩
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨h1, h2⟩

/-! ### Instantiating `PlanR` at leaf suspensions -/

mutual
  /-- Instantiate a `PlanR` at a list of leaf suspensions `(π, v)`. -/
  public def PlanR.buildHedge :
      PlanR Atom Func → List (AtomPerm Atom × Var IVar HVar) → Hedge Atom Func IVar HVar
    | .triT a, _ => [.term (.atom a)]
    | .triH, _ => []
    | .decT f sub, vs => [.term (.app f (PlanR.buildHedge sub vs))]
    | .decR _ subs, vs => PlanR.buildHedgeList subs vs
    | .absT c sub, vs =>
      match PlanR.buildHedge sub vs with
      | [.term t] => [.term (.abs c t)]
      | _ => []
    | .solT, (π, v) :: _ => Hedge.ofVar π v
    | .solT, [] => []
    | .solR, (π, v) :: _ => Hedge.ofVar π v
    | .solR, [] => []

  /-- Instantiate a list of `PlanR`s by consuming consecutive slices of leaf suspensions. -/
  public def PlanR.buildHedgeList :
      List (PlanR Atom Func) → List (AtomPerm Atom × Var IVar HVar) → Hedge Atom Func IVar HVar
    | [], _ => []
    | p :: ps, vs =>
      PlanR.buildHedge p (vs.take p.leafCount) ++ PlanR.buildHedgeList ps (vs.drop p.leafCount)
end

@[simp] public theorem PlanR.buildHedge_triT (a : Atom)
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.buildHedge (Func := Func) (.triT a) vs = [.term (.atom a)] := by rw [PlanR.buildHedge]
@[simp] public theorem PlanR.buildHedge_triH (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.buildHedge (Func := Func) .triH vs = [] := by rw [PlanR.buildHedge]
@[simp] public theorem PlanR.buildHedge_decT (f : Func) (sub : PlanR Atom Func)
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.buildHedge (.decT f sub) vs = [.term (.app f (PlanR.buildHedge sub vs))] := by
  rw [PlanR.buildHedge]
@[simp] public theorem PlanR.buildHedge_decR (al : List (ℕ × ℕ)) (subs : List (PlanR Atom Func))
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.buildHedge (.decR al subs) vs = PlanR.buildHedgeList subs vs := by rw [PlanR.buildHedge]
@[simp] public theorem PlanR.buildHedge_solT (π : AtomPerm Atom) (v : Var IVar HVar)
    (rest : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.buildHedge (Func := Func) .solT ((π, v) :: rest) = Hedge.ofVar π v := by
  rw [PlanR.buildHedge]
@[simp] public theorem PlanR.buildHedge_solR (π : AtomPerm Atom) (v : Var IVar HVar)
    (rest : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.buildHedge (Func := Func) .solR ((π, v) :: rest) = Hedge.ofVar π v := by
  rw [PlanR.buildHedge]
@[simp] public theorem PlanR.buildHedgeList_nil (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.buildHedgeList (Func := Func) [] vs = [] := by rw [PlanR.buildHedgeList]
@[simp] public theorem PlanR.buildHedgeList_cons (p : PlanR Atom Func)
    (ps : List (PlanR Atom Func)) (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.buildHedgeList (p :: ps) vs =
      PlanR.buildHedge p (vs.take p.leafCount) ++
      PlanR.buildHedgeList ps (vs.drop p.leafCount) := by
  rw [PlanR.buildHedgeList]

public theorem PlanR.buildHedge_absT (c : Atom) (sub : PlanR Atom Func)
    (vs : List (AtomPerm Atom × Var IVar HVar)) {t : Term Atom Func IVar HVar}
    (ht : PlanR.buildHedge sub vs = [.term t]) :
    PlanR.buildHedge (.absT c sub) vs = [.term (.abs c t)] := by
  rw [PlanR.buildHedge, ht]

mutual
  /-- Every `Abs-T` node in `p` receives a singleton individual term under `vs`. -/
  public def PlanR.WellTyped :
      PlanR Atom Func → List (AtomPerm Atom × Var IVar HVar) → Prop
    | .triT _, _ => True
    | .triH, _ => True
    | .decT _ sub, vs => PlanR.WellTyped sub vs
    | .decR _ subs, vs => PlanR.WellTypedList subs vs
    | .absT _ sub, vs => PlanR.WellTyped sub vs ∧ ∃ t, PlanR.buildHedge sub vs = [.term t]
    | .solT, vs => vs.length = 1
    | .solR, vs => vs.length = 1

  /-- List-level `WellTyped` for `Dec-R` children. -/
  public def PlanR.WellTypedList :
      List (PlanR Atom Func) → List (AtomPerm Atom × Var IVar HVar) → Prop
    | [], _ => True
    | p :: ps, vs =>
      PlanR.WellTyped p (vs.take p.leafCount) ∧ PlanR.WellTypedList ps (vs.drop p.leafCount)
end

@[simp] public theorem PlanR.wellTyped_triT (a : Atom) (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.WellTyped (Func := Func) (.triT a) vs := by rw [PlanR.WellTyped]; trivial
@[simp] public theorem PlanR.wellTyped_triH (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.WellTyped (Func := Func) .triH vs := by rw [PlanR.WellTyped]; trivial
public theorem PlanR.wellTyped_decT_iff (f : Func) (sub : PlanR Atom Func)
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.WellTyped (.decT f sub) vs ↔ PlanR.WellTyped sub vs := by rw [PlanR.WellTyped]
public theorem PlanR.wellTyped_decR_iff (al : List (ℕ × ℕ)) (subs : List (PlanR Atom Func))
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.WellTyped (.decR al subs) vs ↔ PlanR.WellTypedList subs vs := by rw [PlanR.WellTyped]
public theorem PlanR.wellTyped_absT_iff (c : Atom) (sub : PlanR Atom Func)
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.WellTyped (.absT c sub) vs ↔
      PlanR.WellTyped sub vs ∧ ∃ t, PlanR.buildHedge sub vs = [.term t] := by rw [PlanR.WellTyped]
public theorem PlanR.wellTyped_solT_iff (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.WellTyped (Func := Func) .solT vs ↔ vs.length = 1 := by rw [PlanR.WellTyped]
public theorem PlanR.wellTyped_solR_iff (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.WellTyped (Func := Func) .solR vs ↔ vs.length = 1 := by rw [PlanR.WellTyped]
@[simp] public theorem PlanR.wellTypedList_nil (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.WellTypedList (Func := Func) [] vs := by rw [PlanR.WellTypedList]; trivial
public theorem PlanR.wellTypedList_cons_iff (p : PlanR Atom Func) (ps : List (PlanR Atom Func))
    (vs : List (AtomPerm Atom × Var IVar HVar)) :
    PlanR.WellTypedList (p :: ps) vs ↔
      PlanR.WellTyped p (vs.take p.leafCount) ∧ PlanR.WellTypedList ps (vs.drop p.leafCount) := by
  rw [PlanR.WellTypedList]

/-- Permutation action commutes with `PlanR.buildHedge` and preserves `PlanR.WellTyped`. -/
public theorem PlanR.buildHedge_permAct (ρ : AtomPerm Atom) :
    (∀ (p : PlanR Atom Func) (vs : List (AtomPerm Atom × Var IVar HVar)),
      PlanR.WellTyped p vs →
      PlanR.WellTyped (p.permAct ρ) (vs.map fun pr ↦ (ρ * pr.1, pr.2)) ∧
      PlanR.buildHedge (p.permAct ρ) (vs.map fun pr ↦ (ρ * pr.1, pr.2)) =
        permActHedge ρ (PlanR.buildHedge p vs)) ∧
    (∀ (ps : List (PlanR Atom Func)) (vs : List (AtomPerm Atom × Var IVar HVar)),
      PlanR.WellTypedList ps vs →
      PlanR.WellTypedList (ps.map (PlanR.permAct ρ)) (vs.map fun pr ↦ (ρ * pr.1, pr.2)) ∧
      PlanR.buildHedgeList (ps.map (PlanR.permAct ρ)) (vs.map fun pr ↦ (ρ * pr.1, pr.2)) =
        permActHedge ρ (PlanR.buildHedgeList ps vs)) := by
  have hall : ∀ n : ℕ,
      (∀ (p : PlanR Atom Func) (vs : List (AtomPerm Atom × Var IVar HVar)),
        p.size ≤ n → PlanR.WellTyped p vs →
        PlanR.WellTyped (p.permAct ρ) (vs.map fun pr ↦ (ρ * pr.1, pr.2)) ∧
        PlanR.buildHedge (p.permAct ρ) (vs.map fun pr ↦ (ρ * pr.1, pr.2)) =
          permActHedge ρ (PlanR.buildHedge p vs)) ∧
      (∀ (ps : List (PlanR Atom Func)) (vs : List (AtomPerm Atom × Var IVar HVar)),
        PlanR.sizeList ps ≤ n → PlanR.WellTypedList ps vs →
        PlanR.WellTypedList (ps.map (PlanR.permAct ρ)) (vs.map fun pr ↦ (ρ * pr.1, pr.2)) ∧
        PlanR.buildHedgeList (ps.map (PlanR.permAct ρ)) (vs.map fun pr ↦ (ρ * pr.1, pr.2)) =
          permActHedge ρ (PlanR.buildHedgeList ps vs)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p _ h _ ↦ by cases p <;> simp at h, fun ps _ h _ ↦ by cases ps <;> simp at h⟩
    | succ m ih =>
      refine ⟨fun p vs hp hwt ↦ ?_, fun ps vs hps hwt ↦ ?_⟩
      · cases p with
        | triT a => simp
        | triH => simp
        | decT f sub =>
          have hsub := ih.1 sub vs (by simp at hp; omega) ((PlanR.wellTyped_decT_iff _ _ _).mp hwt)
          refine ⟨(PlanR.wellTyped_decT_iff _ _ _).mpr hsub.1, ?_⟩
          simp [hsub.2]
        | decR al subs =>
          have hsub := ih.2 subs vs (by simp at hp; omega) ((PlanR.wellTyped_decR_iff _ _ _).mp hwt)
          refine ⟨by rw [PlanR.permAct_decR, PlanR.wellTyped_decR_iff]; exact hsub.1, ?_⟩
          simp [hsub.2]
        | absT c sub =>
          rcases (PlanR.wellTyped_absT_iff _ _ _).mp hwt with ⟨hwt', t, ht⟩
          have hsub := ih.1 sub vs (by simp at hp; omega) hwt'
          have ht' : PlanR.buildHedge (sub.permAct ρ) (vs.map fun pr ↦ (ρ * pr.1, pr.2)) =
              [.term (permActTerm ρ t)] := by
            rw [hsub.2, ht]; simp
          refine ⟨(PlanR.wellTyped_absT_iff _ _ _).mpr ⟨hsub.1, permActTerm ρ t, ht'⟩, ?_⟩
          rw [PlanR.permAct_absT, PlanR.buildHedge_absT _ _ _ ht', PlanR.buildHedge_absT _ _ _ ht]
          simp
        | solT =>
          have hlen := (PlanR.wellTyped_solT_iff vs).mp hwt
          rcases vs with _ | ⟨⟨π, v⟩, rest⟩; · simp at hlen
          have hrest : rest = [] := by simpa using hlen
          subst hrest
          refine ⟨(PlanR.wellTyped_solT_iff _).mpr (by simp), ?_⟩
          cases v <;> simp
        | solR =>
          have hlen := (PlanR.wellTyped_solR_iff vs).mp hwt
          rcases vs with _ | ⟨⟨π, v⟩, rest⟩; · simp at hlen
          have hrest : rest = [] := by simpa using hlen
          subst hrest
          refine ⟨(PlanR.wellTyped_solR_iff _).mpr (by simp), ?_⟩
          cases v <;> simp
      · cases ps with
        | nil => simp
        | cons p rest =>
          rcases (PlanR.wellTypedList_cons_iff _ _ _).mp hwt with ⟨hwt1, hwt2⟩
          have h1 := ih.1 p (vs.take p.leafCount) (by simp at hps; omega) hwt1
          have h2 := ih.2 rest (vs.drop p.leafCount) (by simp at hps; omega) hwt2
          rw [List.map_cons, PlanR.wellTypedList_cons_iff, PlanR.buildHedgeList_cons,
            PlanR.buildHedgeList_cons, PlanR.leafCount_permAct, ← List.map_take, ← List.map_drop]
          exact ⟨⟨h1.1, h2.1⟩, by rw [h1.2, h2.2, permActHedge_append]⟩
  exact ⟨fun p vs h ↦ (hall p.size).1 p vs le_rfl h,
    fun ps vs h ↦ (hall (PlanR.sizeList ps)).2 ps vs le_rfl h⟩

/-- Applying a variable-to-suspension substitution `θ` commutes with `PlanR.buildHedge`. -/
public theorem PlanR.buildHedge_apply_susp
    {θ : Subst Atom Func IVar HVar}
    {ρ : Var IVar HVar → AtomPerm Atom} {w : Var IVar HVar → Var IVar HVar}
    (hθ : ∀ v, θ.applyVar v = Hedge.ofVar (ρ v) (w v)) :
    (∀ (p : PlanR Atom Func) (vs : List (AtomPerm Atom × Var IVar HVar)),
      PlanR.WellTyped p vs →
      PlanR.WellTyped p (vs.map fun pr ↦ (pr.1 * ρ pr.2, w pr.2)) ∧
      θ.applyHedge (PlanR.buildHedge p vs) =
        PlanR.buildHedge p (vs.map fun pr ↦ (pr.1 * ρ pr.2, w pr.2))) ∧
    (∀ (ps : List (PlanR Atom Func)) (vs : List (AtomPerm Atom × Var IVar HVar)),
      PlanR.WellTypedList ps vs →
      PlanR.WellTypedList ps (vs.map fun pr ↦ (pr.1 * ρ pr.2, w pr.2)) ∧
      θ.applyHedge (PlanR.buildHedgeList ps vs) =
        PlanR.buildHedgeList ps (vs.map fun pr ↦ (pr.1 * ρ pr.2, w pr.2))) := by
  have hall : ∀ n : ℕ,
      (∀ (p : PlanR Atom Func) (vs : List (AtomPerm Atom × Var IVar HVar)),
        p.size ≤ n → PlanR.WellTyped p vs →
        PlanR.WellTyped p (vs.map fun pr ↦ (pr.1 * ρ pr.2, w pr.2)) ∧
        θ.applyHedge (PlanR.buildHedge p vs) =
          PlanR.buildHedge p (vs.map fun pr ↦ (pr.1 * ρ pr.2, w pr.2))) ∧
      (∀ (ps : List (PlanR Atom Func)) (vs : List (AtomPerm Atom × Var IVar HVar)),
        PlanR.sizeList ps ≤ n → PlanR.WellTypedList ps vs →
        PlanR.WellTypedList ps (vs.map fun pr ↦ (pr.1 * ρ pr.2, w pr.2)) ∧
        θ.applyHedge (PlanR.buildHedgeList ps vs) =
          PlanR.buildHedgeList ps (vs.map fun pr ↦ (pr.1 * ρ pr.2, w pr.2))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p _ h _ ↦ by cases p <;> simp at h, fun ps _ h _ ↦ by cases ps <;> simp at h⟩
    | succ m ih =>
      refine ⟨fun p vs hp hwt ↦ ?_, fun ps vs hps hwt ↦ ?_⟩
      · cases p with
        | triT a => simp
        | triH => simp
        | decT f sub =>
          have hsub := ih.1 sub vs (by simp at hp; omega) ((PlanR.wellTyped_decT_iff _ _ _).mp hwt)
          refine ⟨(PlanR.wellTyped_decT_iff _ _ _).mpr hsub.1, ?_⟩
          simp [hsub.2]
        | decR al subs =>
          have hsub := ih.2 subs vs (by simp at hp; omega) ((PlanR.wellTyped_decR_iff _ _ _).mp hwt)
          refine ⟨(PlanR.wellTyped_decR_iff _ _ _).mpr hsub.1, ?_⟩
          simp [hsub.2]
        | absT c sub =>
          rcases (PlanR.wellTyped_absT_iff _ _ _).mp hwt with ⟨hwt', t, ht⟩
          have hsub := ih.1 sub vs (by simp at hp; omega) hwt'
          have ht' : PlanR.buildHedge sub (vs.map fun pr ↦ (pr.1 * ρ pr.2, w pr.2)) =
              [.term (θ.applyTerm t)] := by
            rw [← hsub.2, ht]; simp
          refine ⟨(PlanR.wellTyped_absT_iff _ _ _).mpr ⟨hsub.1, θ.applyTerm t, ht'⟩, ?_⟩
          rw [PlanR.buildHedge_absT _ _ _ ht, PlanR.buildHedge_absT _ _ _ ht']
          simp
        | solT =>
          have hlen := (PlanR.wellTyped_solT_iff vs).mp hwt
          rcases vs with _ | ⟨⟨π, v⟩, rest⟩; · simp at hlen
          have hrest : rest = [] := by simpa using hlen
          subst hrest
          refine ⟨(PlanR.wellTyped_solT_iff _).mpr (by simp), ?_⟩
          simp only [PlanR.buildHedge_solT, List.map_cons]
          have hv := hθ v
          cases v with
          | ivar x =>
            rw [Subst.applyVar_ivar] at hv
            cases hw : w (.ivar x) with
            | ivar z =>
              rw [hw] at hv
              simp only [Hedge.ofVar_ivar, List.cons.injEq, HedgeElem.term.injEq, and_true] at hv
              simp [hv]
            | hvar Z => rw [hw] at hv; simp at hv
          | hvar X =>
            rw [Subst.applyVar_hvar] at hv
            cases hw : w (.hvar X) with
            | ivar z => rw [hw] at hv; simp [hv]
            | hvar Z => rw [hw] at hv; simp [hv]
        | solR =>
          have hlen := (PlanR.wellTyped_solR_iff vs).mp hwt
          rcases vs with _ | ⟨⟨π, v⟩, rest⟩; · simp at hlen
          have hrest : rest = [] := by simpa using hlen
          subst hrest
          refine ⟨(PlanR.wellTyped_solR_iff _).mpr (by simp), ?_⟩
          simp only [PlanR.buildHedge_solR, List.map_cons]
          have hv := hθ v
          cases v with
          | ivar x =>
            rw [Subst.applyVar_ivar] at hv
            cases hw : w (.ivar x) with
            | ivar z =>
              rw [hw] at hv
              simp only [Hedge.ofVar_ivar, List.cons.injEq, HedgeElem.term.injEq, and_true] at hv
              simp [hv]
            | hvar Z => rw [hw] at hv; simp at hv
          | hvar X =>
            rw [Subst.applyVar_hvar] at hv
            cases hw : w (.hvar X) with
            | ivar z => rw [hw] at hv; simp [hv]
            | hvar Z => rw [hw] at hv; simp [hv]
      · cases ps with
        | nil => simp
        | cons p rest =>
          rcases (PlanR.wellTypedList_cons_iff _ _ _).mp hwt with ⟨hwt1, hwt2⟩
          have h1 := ih.1 p (vs.take p.leafCount) (by simp at hps; omega) hwt1
          have h2 := ih.2 rest (vs.drop p.leafCount) (by simp at hps; omega) hwt2
          rw [PlanR.wellTypedList_cons_iff, PlanR.buildHedgeList_cons, PlanR.buildHedgeList_cons,
            ← List.map_take, ← List.map_drop, Subst.applyHedge_append]
          exact ⟨⟨h1.1, h2.1⟩, by rw [h1.2, h2.2]⟩
  exact ⟨fun p vs h ↦ (hall p.size).1 p vs le_rfl h,
    fun ps vs h ↦ (hall (PlanR.sizeList ps)).2 ps vs le_rfl h⟩

/-- Every valid `PlanR` instantiated at leaf suspensions where singleton-term leaves receive
individual variables is `WellTyped`, and produces a singleton individual term whenever both input
hedges are singleton terms. -/
public theorem PlanR.valid_wellTyped_and_term [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar} {Δ : FreshCtx Atom IVar HVar}
    {p : PlanR Atom Func} {s q : Hedge Atom Func IVar HVar}
    {ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
    (hv : PlanR.Valid A R Δ p s q ls) :
    ∀ {vs : List (AtomPerm Atom × Var IVar HVar)} (hlen : vs.length = ls.length),
      (∀ k (hk : k < ls.length),
        (∃ t₁, ls[k].1 = [.term t₁]) → (∃ t₂, ls[k].2 = [.term t₂]) →
        ∃ x, (vs[k]'(by omega)).2 = .ivar x) →
      PlanR.WellTyped p vs ∧
      ((∃ t₁, s = [.term t₁]) → (∃ t₂, q = [.term t₂]) →
        ∃ t, PlanR.buildHedge p vs = [.term t]) := by
  induction hv with
  | triT a =>
    intro _ _ _
    exact ⟨PlanR.wellTyped_triT a _, fun _ _ ↦ ⟨.atom a, by simp⟩⟩
  | triH =>
    intro _ _ _
    exact ⟨PlanR.wellTyped_triH _, fun ⟨_, h⟩ _ ↦ by cases h⟩
  | decT f s q sub ls _ ih =>
    intro vs hlen hiv
    rcases ih hlen hiv with ⟨hwt, _⟩
    exact ⟨(PlanR.wellTyped_decT_iff f sub vs).mpr hwt,
      fun _ _ ↦ ⟨.app f (PlanR.buildHedge sub vs), by simp⟩⟩
  | decR s q al subs lss hnsing _ _ hlen_s hlss hv_k ih =>
    intro vs hlen hiv
    have hlist : ∀ (ps : List (PlanR Atom Func))
        (lss' : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
        (ws : List (AtomPerm Atom × Var IVar HVar))
        (hpl : ps.length = lss'.length) (hwl : ws.length = (lss'.flatMap id).length),
        (∀ i (hi : i < ps.length),
          (lss'[i]'(by omega)).length = ps[i].leafCount ∧
          ∀ us : List (AtomPerm Atom × Var IVar HVar),
            (hus : us.length = (lss'[i]'(by omega)).length) →
            (∀ k (hk : k < (lss'[i]'(by omega)).length),
              (∃ t₁, (lss'[i]'(by omega))[k].1 = [.term t₁]) →
              (∃ t₂, (lss'[i]'(by omega))[k].2 = [.term t₂]) →
              ∃ x, (us[k]'(by omega)).2 = .ivar x) →
            PlanR.WellTyped ps[i] us) →
        (∀ k (hk : k < (lss'.flatMap id).length),
          (∃ t₁, (lss'.flatMap id)[k].1 = [.term t₁]) →
          (∃ t₂, (lss'.flatMap id)[k].2 = [.term t₂]) →
          ∃ x, (ws[k]'(by omega)).2 = .ivar x) →
        PlanR.WellTypedList ps ws := by
      intro ps
      induction ps with
      | nil => intro _ _ _ _ _ _; exact PlanR.wellTypedList_nil _
      | cons hd tl iht =>
        intro lss' ws hpl hwl hstep hiv'
        rcases lss' with _ | ⟨ls0, lst⟩; · simp at hpl
        have h0 := hstep 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        have hwl' : ws.length = ls0.length + (lst.flatMap id).length := by
          simpa [List.flatMap_cons, List.length_append] using hwl
        have ht_len : (ws.take hd.leafCount).length = ls0.length := by rw [List.length_take]; omega
        have hd_len : (ws.drop hd.leafCount).length = (lst.flatMap id).length := by
          rw [List.length_drop]; omega
        rw [PlanR.wellTypedList_cons_iff]
        refine ⟨h0.2 (ws.take hd.leafCount) ht_len (fun k hk ht₁ ht₂ ↦ ?_),
          iht lst (ws.drop hd.leafCount) (by simpa using hpl) hd_len
            (fun i hi ↦ hstep (i + 1) (Nat.add_lt_add_right hi 1)) (fun k hk ht₁ ht₂ ↦ ?_)⟩
        · have hk' : k < ((ls0 :: lst).flatMap id).length := by
            simp only [List.flatMap_cons, id_eq, List.length_append]; omega
          have heq_ls : ((ls0 :: lst).flatMap id)[k] = ls0[k] := by
            simpa only [List.flatMap_cons, id_eq] using List.getElem_append_left hk
          have heq_ws : (ws.take hd.leafCount)[k]'(by omega) = ws[k]'(by omega) := List.getElem_take
          rw [heq_ws]
          exact hiv' k hk' (by rw [heq_ls]; exact ht₁) (by rw [heq_ls]; exact ht₂)
        · have hk' : ls0.length + k < ((ls0 :: lst).flatMap id).length := by
            simp only [List.flatMap_cons, id_eq, List.length_append]; omega
          have heq_ls : ((ls0 :: lst).flatMap id)[ls0.length + k] = (lst.flatMap id)[k] := by
            simpa only [List.flatMap_cons, id_eq, Nat.add_sub_cancel_left] using
              List.getElem_append_right (as := ls0) (bs := lst.flatMap id)
                (i := ls0.length + k) (Nat.le_add_right _ _)
          have heq_ws : (ws.drop hd.leafCount)[k]'(by omega) = ws[ls0.length + k]'(by omega) := by
            rw [List.getElem_drop]; congr 1; exact congrArg (· + k) h0.1.symm
          rw [heq_ws]
          exact hiv' (ls0.length + k) hk' (by rw [heq_ls]; exact ht₁) (by rw [heq_ls]; exact ht₂)
    refine ⟨(PlanR.wellTyped_decR_iff al subs vs).mpr
      (hlist subs lss vs (by omega) hlen (fun i hi ↦ by
        have hi' : i < 2 * al.length + 1 := by omega
        exact ⟨(hv_k i hi').length_eq, fun us hus hiv' ↦ (ih i hi' hus hiv').1⟩) hiv), ?_⟩
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    exact (hnsing ⟨by simp [ht₁], by simp [ht₂]⟩).elim
  | absT a b c t₁ t₂ sub ls _ _ _ _ ih =>
    intro vs hlen hiv
    rcases ih hlen hiv with ⟨hwt, hterm⟩
    rcases hterm ⟨_, rfl⟩ ⟨_, rfl⟩ with ⟨t, ht⟩
    exact ⟨(PlanR.wellTyped_absT_iff c sub vs).mpr ⟨hwt, t, ht⟩,
      fun _ _ ↦ ⟨.abs c t, PlanR.buildHedge_absT c sub vs ht⟩⟩
  | solT r₁ r₂ _ =>
    intro vs hlen hiv
    refine ⟨(PlanR.wellTyped_solT_iff vs).mpr (by simpa using hlen), fun ht₁ ht₂ ↦ ?_⟩
    rcases vs with _ | ⟨⟨π, v⟩, rest⟩; · simp at hlen
    rcases hiv 0 (by simp) ht₁ ht₂ with ⟨x, hx⟩
    simp only [List.getElem_cons_zero] at hx
    exact ⟨.ivar π x, by simp [hx]⟩
  | solR s q hcond =>
    intro vs hlen _
    refine ⟨(PlanR.wellTyped_solR_iff vs).mpr (by simpa using hlen), fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ ?_⟩
    exact ((solRCond_iff.mp hcond).2.1 ⟨by simp [h1], by simp [h2]⟩).elim

/-- Freshness preservation for an instantiated valid `PlanR`. -/
public theorem PlanR.valid_fresh [DecidableEq Atom]
    {A : Finset Atom} {R : RigidityFn Atom Func IVar HVar}
    {Δ Γ : FreshCtx Atom IVar HVar}
    {p : PlanR Atom Func} {s q : Hedge Atom Func IVar HVar}
    {ls : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)}
    (hv : PlanR.Valid A R Δ p s q ls) :
    ∀ {vs : List (AtomPerm Atom × Var IVar HVar)} (hlen : vs.length = ls.length),
      PlanR.WellTyped p vs →
      (∀ k (hk : k < ls.length), ∀ d ∈ A,
        FreshHedge Δ d ls[k].1 → FreshHedge Δ d ls[k].2 →
        (AtomPerm.apply (vs[k]'(by omega)).1⁻¹ d, (vs[k]'(by omega)).2) ∈ Γ) →
      ∀ a ∈ A, FreshHedge Δ a s → FreshHedge Δ a q →
        FreshHedge Γ a (PlanR.buildHedge p vs) := by
  induction hv with
  | triT b =>
    intro vs _ _ _ a _ hf1 _
    simp only [freshHedge_cons, freshElem_term, freshTerm_atom, freshHedge_nil, and_true] at hf1
    simp [hf1]
  | triH =>
    intro _ _ _ _ _ _ _ _
    simp
  | decT f s q sub ls _ ih =>
    intro vs hlen hwt hctx a haA hf1 hf2
    simp only [freshHedge_cons, freshElem_term, freshTerm_app, freshHedge_nil, and_true] at hf1 hf2
    simp only [PlanR.buildHedge_decT, freshHedge_cons, freshElem_term, freshTerm_app,
      freshHedge_nil, and_true]
    exact ih hlen ((PlanR.wellTyped_decT_iff f sub vs).mp hwt) hctx a haA hf1 hf2
  | decR s q al subs lss _ hal _ hlen_s hlss hv_k ih =>
    intro vs hlen hwt hctx a haA hf1 hf2
    have hval := isAlignment_iff.mp (R.valid (hseq s) (hseq q) al hal)
    have hbnd : ∀ r ∈ al, r.1 < s.length ∧ r.2 < q.length := fun r hr ↦ by
      rcases hval.2.2 r hr with ⟨h₁, h₂, _, _⟩
      exact ⟨by simpa using h₁, by simpa using h₂⟩
    have hfs := alignPieces_flatMap_fst al s q hval.1 (fun r hr ↦ (hbnd r hr).1)
    have hfq := alignPieces_flatMap_snd al s q hval.2.1 (fun r hr ↦ (hbnd r hr).2)
    have hfr_piece : ∀ k (hk : k < 2 * al.length + 1),
        FreshHedge Δ a ((alignPieces al s q)[k]'(by rw [alignPieces_length]; exact hk)).1 ∧
        FreshHedge Δ a ((alignPieces al s q)[k]'(by rw [alignPieces_length]; exact hk)).2 := by
      have hfm : ∀ (f : Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar →
            Hedge Atom Func IVar HVar)
          (l : List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)),
          FreshHedge Δ a (l.flatMap f) → ∀ x ∈ l, FreshHedge Δ a (f x) := by
        intro f l
        induction l with
        | nil => intro _ _ h; cases h
        | cons x rest ihf =>
          intro h y hy
          simp only [List.flatMap_cons, freshHedge_append] at h
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact h.1
          · exact ihf h.2 y hy'
      intro k hk
      have hkm := List.getElem_mem (l := alignPieces al s q) (n := k)
        (by rw [alignPieces_length]; exact hk)
      exact ⟨hfm Prod.fst _ (by rwa [hfs]) _ hkm, hfm Prod.snd _ (by rwa [hfq]) _ hkm⟩
    have hlist : ∀ (ps : List (PlanR Atom Func))
        (lss' : List (List (Hedge Atom Func IVar HVar × Hedge Atom Func IVar HVar)))
        (ws : List (AtomPerm Atom × Var IVar HVar))
        (hpl : ps.length = lss'.length) (hwl : ws.length = (lss'.flatMap id).length),
        PlanR.WellTypedList ps ws →
        (∀ i (hi : i < ps.length),
          (lss'[i]'(by omega)).length = ps[i].leafCount ∧
          ∀ us : List (AtomPerm Atom × Var IVar HVar),
            (hus : us.length = (lss'[i]'(by omega)).length) →
            PlanR.WellTyped ps[i] us →
            (∀ k (hk : k < (lss'[i]'(by omega)).length), ∀ d ∈ A,
              FreshHedge Δ d (lss'[i]'(by omega))[k].1 →
              FreshHedge Δ d (lss'[i]'(by omega))[k].2 →
              (AtomPerm.apply (us[k]'(by omega)).1⁻¹ d, (us[k]'(by omega)).2) ∈ Γ) →
            FreshHedge Γ a (PlanR.buildHedge ps[i] us)) →
        (∀ k (hk : k < (lss'.flatMap id).length), ∀ d ∈ A,
          FreshHedge Δ d (lss'.flatMap id)[k].1 → FreshHedge Δ d (lss'.flatMap id)[k].2 →
          (AtomPerm.apply (ws[k]'(by omega)).1⁻¹ d, (ws[k]'(by omega)).2) ∈ Γ) →
        FreshHedge Γ a (PlanR.buildHedgeList ps ws) := by
      intro ps
      induction ps with
      | nil => intro _ _ _ _ _ _ _; simp
      | cons hd tl iht =>
        intro lss' ws hpl hwl hwtl hstep hctx'
        rcases lss' with _ | ⟨ls0, lst⟩; · simp at hpl
        rcases (PlanR.wellTypedList_cons_iff _ _ _).mp hwtl with ⟨hwt1, hwt2⟩
        have h0 := hstep 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        have hwl' : ws.length = ls0.length + (lst.flatMap id).length := by
          simpa [List.flatMap_cons, List.length_append] using hwl
        have ht_len : (ws.take hd.leafCount).length = ls0.length := by rw [List.length_take]; omega
        have hd_len : (ws.drop hd.leafCount).length = (lst.flatMap id).length := by
          rw [List.length_drop]; omega
        rw [PlanR.buildHedgeList_cons, freshHedge_append]
        refine ⟨h0.2 (ws.take hd.leafCount) ht_len hwt1 (fun k hk d hdA h1 h2 ↦ ?_),
          iht lst (ws.drop hd.leafCount) (by simpa using hpl) hd_len hwt2
            (fun i hi ↦ hstep (i + 1) (Nat.add_lt_add_right hi 1))
            (fun k hk d hdA h1 h2 ↦ ?_)⟩
        · have hk' : k < ((ls0 :: lst).flatMap id).length := by
            simp only [List.flatMap_cons, id_eq, List.length_append]; omega
          have heq_ls : ((ls0 :: lst).flatMap id)[k] = ls0[k] := by
            simpa only [List.flatMap_cons, id_eq] using List.getElem_append_left hk
          have heq_ws : (ws.take hd.leafCount)[k]'(by omega) = ws[k]'(by omega) := List.getElem_take
          rw [heq_ws]
          exact hctx' k hk' d hdA (by rw [heq_ls]; exact h1) (by rw [heq_ls]; exact h2)
        · have hk' : ls0.length + k < ((ls0 :: lst).flatMap id).length := by
            simp only [List.flatMap_cons, id_eq, List.length_append]; omega
          have heq_ls : ((ls0 :: lst).flatMap id)[ls0.length + k] = (lst.flatMap id)[k] := by
            simpa only [List.flatMap_cons, id_eq, Nat.add_sub_cancel_left] using
              List.getElem_append_right (as := ls0) (bs := lst.flatMap id)
                (i := ls0.length + k) (Nat.le_add_right _ _)
          have heq_ws : (ws.drop hd.leafCount)[k]'(by omega) = ws[ls0.length + k]'(by omega) := by
            rw [List.getElem_drop]; congr 1; exact congrArg (· + k) h0.1.symm
          rw [heq_ws]
          exact hctx' (ls0.length + k) hk' d hdA (by rw [heq_ls]; exact h1)
            (by rw [heq_ls]; exact h2)
    rw [PlanR.buildHedge_decR]
    exact hlist subs lss vs (by omega) hlen ((PlanR.wellTyped_decR_iff al subs vs).mp hwt)
      (fun i hi ↦ by
        have hi' : i < 2 * al.length + 1 := by omega
        exact ⟨(hv_k i hi').length_eq, fun us hus hwtu hctxu ↦
          ih i hi' hus hwtu hctxu a haA (hfr_piece i hi').1 (hfr_piece i hi').2⟩) hctx
  | absT a₁ a₂ c t₁ t₂ sub ls _ hfc₁ hfc₂ _ ih =>
    intro vs hlen hwt hctx a haA hf1 hf2
    rcases (PlanR.wellTyped_absT_iff c sub vs).mp hwt with ⟨hwt', t, ht⟩
    rw [PlanR.buildHedge_absT c sub vs ht]
    simp only [freshHedge_cons, freshElem_term, freshHedge_nil, and_true] at hf1 hf2 ⊢
    by_cases hac : a = c
    · subst hac; exact freshTerm_abs_self Γ a t
    · rw [freshTerm_abs]
      refine Or.inr ?_
      have hsub := ih hlen hwt' hctx a haA
        (by simpa using freshTerm_swap_abs_body hac hfc₁ hf1)
        (by simpa using freshTerm_swap_abs_body hac hfc₂ hf2)
      rw [ht] at hsub
      simpa using hsub
  | solT r₁ r₂ _ =>
    intro vs hlen _ hctx a haA hf1 hf2
    rcases vs with _ | ⟨⟨π, v⟩, rest⟩; · simp at hlen
    have hm := hctx 0 (by simp) a haA hf1 hf2
    simp only [List.getElem_cons_zero] at hm
    cases v <;> simpa using hm
  | solR s q _ =>
    intro vs hlen _ hctx a haA hf1 hf2
    rcases vs with _ | ⟨⟨π, v⟩, rest⟩; · simp at hlen
    have hm := hctx 0 (by simp) a haA hf1 hf2
    simp only [List.getElem_cons_zero] at hm
    cases v <;> simpa using hm

/-- `PlanR.buildHedge` respects leaf-by-leaf `α`-equivalence. -/
public theorem PlanR.buildHedge_alphaEq [DecidableEq Atom] {Γ : FreshCtx Atom IVar HVar} :
    (∀ (p : PlanR Atom Func) (vs₁ vs₂ : List (AtomPerm Atom × Var IVar HVar))
      (h1 : vs₁.length = p.leafCount) (h2 : vs₂.length = p.leafCount),
      PlanR.WellTyped p vs₁ → PlanR.WellTyped p vs₂ →
      (∀ k (hk : k < p.leafCount),
        AlphaEqHedge Γ (Hedge.ofVar (Func := Func) (vs₁[k]'(by omega)).1 (vs₁[k]'(by omega)).2)
          (Hedge.ofVar (Func := Func) (vs₂[k]'(by omega)).1 (vs₂[k]'(by omega)).2)) →
      AlphaEqHedge Γ (PlanR.buildHedge p vs₁) (PlanR.buildHedge p vs₂)) ∧
    (∀ (ps : List (PlanR Atom Func)) (vs₁ vs₂ : List (AtomPerm Atom × Var IVar HVar))
      (h1 : vs₁.length = (ps.map PlanR.leafCount).sum)
      (h2 : vs₂.length = (ps.map PlanR.leafCount).sum),
      PlanR.WellTypedList ps vs₁ → PlanR.WellTypedList ps vs₂ →
      (∀ k (hk : k < (ps.map PlanR.leafCount).sum),
        AlphaEqHedge Γ (Hedge.ofVar (Func := Func) (vs₁[k]'(by omega)).1 (vs₁[k]'(by omega)).2)
          (Hedge.ofVar (Func := Func) (vs₂[k]'(by omega)).1 (vs₂[k]'(by omega)).2)) →
      AlphaEqHedge Γ (PlanR.buildHedgeList ps vs₁) (PlanR.buildHedgeList ps vs₂)) := by
  have hall : ∀ n : ℕ,
      (∀ (p : PlanR Atom Func) (vs₁ vs₂ : List (AtomPerm Atom × Var IVar HVar)),
        p.size ≤ n → (h1 : vs₁.length = p.leafCount) → (h2 : vs₂.length = p.leafCount) →
        PlanR.WellTyped p vs₁ → PlanR.WellTyped p vs₂ →
        (∀ k (hk : k < p.leafCount),
          AlphaEqHedge Γ (Hedge.ofVar (Func := Func) (vs₁[k]'(by omega)).1 (vs₁[k]'(by omega)).2)
            (Hedge.ofVar (Func := Func) (vs₂[k]'(by omega)).1 (vs₂[k]'(by omega)).2)) →
        AlphaEqHedge Γ (PlanR.buildHedge p vs₁) (PlanR.buildHedge p vs₂)) ∧
      (∀ (ps : List (PlanR Atom Func)) (vs₁ vs₂ : List (AtomPerm Atom × Var IVar HVar)),
        PlanR.sizeList ps ≤ n →
        (h1 : vs₁.length = (ps.map PlanR.leafCount).sum) →
        (h2 : vs₂.length = (ps.map PlanR.leafCount).sum) →
        PlanR.WellTypedList ps vs₁ → PlanR.WellTypedList ps vs₂ →
        (∀ k (hk : k < (ps.map PlanR.leafCount).sum),
          AlphaEqHedge Γ (Hedge.ofVar (Func := Func) (vs₁[k]'(by omega)).1 (vs₁[k]'(by omega)).2)
            (Hedge.ofVar (Func := Func) (vs₂[k]'(by omega)).1 (vs₂[k]'(by omega)).2)) →
        AlphaEqHedge Γ (PlanR.buildHedgeList ps vs₁) (PlanR.buildHedgeList ps vs₂)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun p _ _ h _ _ _ _ _ ↦ by cases p <;> simp at h,
        fun ps _ _ h _ _ _ _ _ ↦ by cases ps <;> simp at h⟩
    | succ m ih =>
      refine ⟨fun p vs₁ vs₂ hp h1 h2 hw1 hw2 hpt ↦ ?_,
        fun ps vs₁ vs₂ hps h1 h2 hw1 hw2 hpt ↦ ?_⟩
      · cases p with
        | triT a => simp [alphaEqHedge_refl]
        | triH => simp
        | decT f sub =>
          simp only [PlanR.buildHedge_decT, alphaEqHedge_cons_cons, alphaEqElem_term_term,
            alphaEqTerm_app_app, alphaEqHedge_nil_nil, and_true, true_and]
          exact ih.1 sub vs₁ vs₂ (by simp at hp; omega) (by simpa using h1) (by simpa using h2)
            ((PlanR.wellTyped_decT_iff f sub vs₁).mp hw1)
            ((PlanR.wellTyped_decT_iff f sub vs₂).mp hw2) (fun k hk ↦ hpt k (by simpa using hk))
        | decR al subs =>
          simp only [PlanR.buildHedge_decR]
          exact ih.2 subs vs₁ vs₂ (by simp at hp; omega) (by simpa using h1) (by simpa using h2)
            ((PlanR.wellTyped_decR_iff al subs vs₁).mp hw1)
            ((PlanR.wellTyped_decR_iff al subs vs₂).mp hw2) (fun k hk ↦ hpt k (by simpa using hk))
        | absT c sub =>
          rcases (PlanR.wellTyped_absT_iff c sub vs₁).mp hw1 with ⟨hw1', t₁, ht₁⟩
          rcases (PlanR.wellTyped_absT_iff c sub vs₂).mp hw2 with ⟨hw2', t₂, ht₂⟩
          rw [PlanR.buildHedge_absT c sub vs₁ ht₁, PlanR.buildHedge_absT c sub vs₂ ht₂]
          have hsub := ih.1 sub vs₁ vs₂ (by simp at hp; omega)
            (by simpa using h1) (by simpa using h2)
            hw1' hw2' (fun k hk ↦ hpt k (by simpa using hk))
          rw [ht₁, ht₂, alphaEqHedge_cons_cons, alphaEqElem_term_term] at hsub
          simpa [alphaEqTerm_abs_same] using hsub.1
        | solT =>
          rcases vs₁ with _ | ⟨⟨π₁, v₁⟩, _⟩; · simp at h1
          rcases vs₂ with _ | ⟨⟨π₂, v₂⟩, _⟩; · simp at h2
          simpa using hpt 0 (by simp)
        | solR =>
          rcases vs₁ with _ | ⟨⟨π₁, v₁⟩, _⟩; · simp at h1
          rcases vs₂ with _ | ⟨⟨π₂, v₂⟩, _⟩; · simp at h2
          simpa using hpt 0 (by simp)
      · cases ps with
        | nil => simp
        | cons p ps' =>
          have h1' : vs₁.length = p.leafCount + (ps'.map PlanR.leafCount).sum := by
            simpa [List.map_cons, List.sum_cons] using h1
          have h2' : vs₂.length = p.leafCount + (ps'.map PlanR.leafCount).sum := by
            simpa [List.map_cons, List.sum_cons] using h2
          rcases (PlanR.wellTypedList_cons_iff p ps' vs₁).mp hw1 with ⟨hw1a, hw1b⟩
          rcases (PlanR.wellTypedList_cons_iff p ps' vs₂).mp hw2 with ⟨hw2a, hw2b⟩
          simp only [PlanR.buildHedgeList_cons]
          apply alphaEqHedge_append
          · exact ih.1 p _ _ (by simp at hps; omega) (by rw [List.length_take]; omega)
              (by rw [List.length_take]; omega) hw1a hw2a (fun k hk ↦ by
                have hk' : k < ((p :: ps').map PlanR.leafCount).sum := by
                  simp only [List.map_cons, List.sum_cons]; omega
                simpa [List.getElem_take] using hpt k hk')
          · exact ih.2 ps' _ _ (by simp at hps; omega) (by rw [List.length_drop]; omega)
              (by rw [List.length_drop]; omega) hw1b hw2b (fun k hk ↦ by
                have hk' : p.leafCount + k < ((p :: ps').map PlanR.leafCount).sum := by
                  simp only [List.map_cons, List.sum_cons]; omega
                simpa [List.getElem_drop] using hpt (p.leafCount + k) hk')
  exact ⟨fun p vs₁ vs₂ ↦ (hall p.size).1 p vs₁ vs₂ le_rfl,
    fun ps vs₁ vs₂ ↦ (hall (PlanR.sizeList ps)).2 ps vs₁ vs₂ le_rfl⟩

end RigidCompletenessPlan

end Papers.arxiv_2509_25023
