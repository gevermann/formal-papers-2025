module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Melvin Kallmayer, Leo
   Wennmann, "A Simple Algorithm for Trimmed Multipoint Evaluation", arXiv:2507.00196,
   https://arxiv.org/abs/2507.00196. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Field-Operation Query Model and Free-Monad Combinators

Algebraic computation model for unit-cost field operations (`+`, `-`, `*`, `/`) over an
arbitrary field `F`, built directly on `Cslib.FreeM`. Programs written in `FreeM (FieldQuery F)`
require only `[Zero F] [One F]` (not `[Field F]`), ensuring every arithmetic operation is
explicitly recorded as a query and structurally counted by `Cslib.FreeM.countQueries`.

## Main definitions

* `Papers.arxiv_2507_00196.FieldQuery`: algebraic field-operation signature (`add`, `sub`,
  `mul`, `div`), together with `FieldQuery.honest` and `NoDivZero`.
* `Papers.arxiv_2507_00196.tabulateFin`, `tabulateList`, `mapMList`, `foldlMList`:
  universe-polymorphic `FreeM` combinators with exact evaluation, query-count, and
  no-division-by-zero laws.
* `Papers.arxiv_2507_00196.dotFilterProg`: filtered dot product over `Fin m` using at most
  `2 * m` field operations and zero divisions.
-/

public section

namespace Papers.arxiv_2507_00196

universe u v

open Cslib

/-! ### Field-operation query signature -/

/-- Field-operation queries: addition, subtraction, multiplication, and division over `F`. -/
inductive FieldQuery (F : Type u) : Type u → Type u where
  /-- Addition query `a + b`. -/
  | add (a b : F) : FieldQuery F F
  /-- Subtraction query `a - b`. -/
  | sub (a b : F) : FieldQuery F F
  /-- Multiplication query `a * b`. -/
  | mul (a b : F) : FieldQuery F F
  /-- Division query `a / b`. -/
  | div (a b : F) : FieldQuery F F

namespace FieldQuery

variable {F : Type u}

/-- Lift an addition query into `FreeM (FieldQuery F)`. -/
abbrev doAdd (a b : F) : FreeM (FieldQuery F) F := FreeM.lift (.add a b)

/-- Lift a subtraction query into `FreeM (FieldQuery F)`. -/
abbrev doSub (a b : F) : FreeM (FieldQuery F) F := FreeM.lift (.sub a b)

/-- Lift a multiplication query into `FreeM (FieldQuery F)`. -/
abbrev doMul (a b : F) : FreeM (FieldQuery F) F := FreeM.lift (.mul a b)

/-- Lift a division query into `FreeM (FieldQuery F)`. -/
abbrev doDiv (a b : F) : FreeM (FieldQuery F) F := FreeM.lift (.div a b)

/-- Honest field-operation oracle interpreting each query by the actual field operations. -/
@[expose] def honest [Add F] [Sub F] [Mul F] [Div F] {ι : Type u} : FieldQuery F ι → ι
  | .add a b => a + b
  | .sub a b => a - b
  | .mul a b => a * b
  | .div a b => a / b

@[simp] theorem honest_add [Add F] [Sub F] [Mul F] [Div F] (a b : F) :
    honest (.add a b) = a + b := rfl

@[simp] theorem honest_sub [Add F] [Sub F] [Mul F] [Div F] (a b : F) :
    honest (.sub a b) = a - b := rfl

@[simp] theorem honest_mul [Add F] [Sub F] [Mul F] [Div F] (a b : F) :
    honest (.mul a b) = a * b := rfl

@[simp] theorem honest_div [Add F] [Sub F] [Mul F] [Div F] (a b : F) :
    honest (.div a b) = a / b := rfl

theorem eval_doAdd [Add F] [Sub F] [Mul F] [Div F] (a b : F) :
    (doAdd a b).eval honest = a + b := rfl

theorem eval_doSub [Add F] [Sub F] [Mul F] [Div F] (a b : F) :
    (doSub a b).eval honest = a - b := rfl

theorem eval_doMul [Add F] [Sub F] [Mul F] [Div F] (a b : F) :
    (doMul a b).eval honest = a * b := rfl

theorem eval_doDiv [Add F] [Sub F] [Mul F] [Div F] (a b : F) :
    (doDiv a b).eval honest = a / b := rfl

theorem countQueries_doAdd (oracle : {ι : Type u} → FieldQuery F ι → ι) (a b : F) :
    (doAdd a b).countQueries oracle = 1 :=
  FreeM.countQueries_lift oracle (.add a b)

theorem countQueries_doSub (oracle : {ι : Type u} → FieldQuery F ι → ι) (a b : F) :
    (doSub a b).countQueries oracle = 1 :=
  FreeM.countQueries_lift oracle (.sub a b)

theorem countQueries_doMul (oracle : {ι : Type u} → FieldQuery F ι → ι) (a b : F) :
    (doMul a b).countQueries oracle = 1 :=
  FreeM.countQueries_lift oracle (.mul a b)

theorem countQueries_doDiv (oracle : {ι : Type u} → FieldQuery F ι → ι) (a b : F) :
    (doDiv a b).countQueries oracle = 1 :=
  FreeM.countQueries_lift oracle (.div a b)

end FieldQuery

/-! ### Division-by-zero safety predicate -/

/-- A single `FieldQuery` operation is safe from division by zero. -/
def FieldQuery.OpSafe {F : Type u} [Zero F] {ι : Type u} : FieldQuery F ι → Prop
  | .add _ _ => True
  | .sub _ _ => True
  | .mul _ _ => True
  | .div _ b => b ≠ 0

/-- Every division query encountered along the execution path determined by `oracle` has a
nonzero denominator. -/
def NoDivZero {F : Type u} [Zero F] {α : Type u}
    (oracle : {ι : Type u} → FieldQuery F ι → ι) : FreeM (FieldQuery F) α → Prop
  | .pure _ => True
  | .liftBind op cont => op.OpSafe ∧ NoDivZero oracle (cont (oracle op))

@[simp] theorem noDivZero_pure {F : Type u} [Zero F] {α : Type u}
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (a : α) :
    NoDivZero oracle (pure a : FreeM (FieldQuery F) α) :=
  trivial

@[simp] theorem noDivZero_lift {F : Type u} [Zero F] {ι : Type u}
    (oracle : {ι' : Type u} → FieldQuery F ι' → ι') (op : FieldQuery F ι) :
    NoDivZero oracle (FreeM.lift op) ↔ op.OpSafe :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩

theorem noDivZero_doAdd {F : Type u} [Zero F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (a b : F) :
    NoDivZero oracle (FieldQuery.doAdd a b) :=
  ⟨trivial, trivial⟩

theorem noDivZero_doSub {F : Type u} [Zero F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (a b : F) :
    NoDivZero oracle (FieldQuery.doSub a b) :=
  ⟨trivial, trivial⟩

theorem noDivZero_doMul {F : Type u} [Zero F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (a b : F) :
    NoDivZero oracle (FieldQuery.doMul a b) :=
  ⟨trivial, trivial⟩

theorem noDivZero_doDiv {F : Type u} [Zero F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) {a b : F} (hb : b ≠ 0) :
    NoDivZero oracle (FieldQuery.doDiv a b) :=
  ⟨hb, trivial⟩

theorem noDivZero_bind {F : Type u} [Zero F] {α β : Type u}
    (oracle : {ι : Type u} → FieldQuery F ι → ι)
    {p : FreeM (FieldQuery F) α} {f : α → FreeM (FieldQuery F) β}
    (hp : NoDivZero oracle p) (hf : NoDivZero oracle (f (p.eval oracle))) :
    NoDivZero oracle (p >>= f) := by
  induction p with
  | pure a => simpa using hf
  | lift_bind op cont ih =>
    change op.OpSafe ∧ NoDivZero oracle ((cont (oracle op)) >>= f)
    exact ⟨hp.1, ih (oracle op) hp.2 (by simpa [FreeM.eval_liftBind] using hf)⟩

theorem noDivZero_map {F : Type u} [Zero F] {α β : Type u}
    (oracle : {ι : Type u} → FieldQuery F ι → ι)
    {p : FreeM (FieldQuery F) α} (f : α → β) (hp : NoDivZero oracle p) :
    NoDivZero oracle (f <$> p) := by
  rw [← FreeM.map_eq_map, ← FreeM.bind_pure_comp]
  exact noDivZero_bind oracle hp (noDivZero_pure oracle _)

/-! ### Universe-polymorphic `FreeM` tabulation and loop combinators -/

section Combinators

variable {Q : Type u → Type v}

/-- Run `f 0, …, f (n - 1)` sequentially and collect the outputs as a function `Fin n → α`. -/
@[expose] def tabulateFin {α : Type u} : (n : ℕ) → (Fin n → FreeM Q α) → FreeM Q (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n + 1, f => do
    let a ← f 0
    let rest ← tabulateFin n (fun i ↦ f i.succ)
    return Fin.cons a rest

theorem eval_tabulateFin {α : Type u} (oracle : {ι : Type u} → Q ι → ι) :
    ∀ (n : ℕ) (f : Fin n → FreeM Q α),
      (tabulateFin n f).eval oracle = fun i ↦ (f i).eval oracle
  | 0, _ => funext fun i ↦ i.elim0
  | n + 1, f => by
    simp only [tabulateFin, FreeM.eval_bind, FreeM.eval_pure, eval_tabulateFin oracle n]
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

theorem countQueries_tabulateFin {α : Type u} (oracle : {ι : Type u} → Q ι → ι) :
    ∀ (n : ℕ) (f : Fin n → FreeM Q α),
      (tabulateFin n f).countQueries oracle = ∑ i : Fin n, (f i).countQueries oracle
  | 0, _ => by simp [tabulateFin]
  | n + 1, f => by
    simp only [tabulateFin, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      countQueries_tabulateFin oracle n, Fin.sum_univ_succ]

theorem noDivZero_tabulateFin {F : Type u} [Zero F] {α : Type u}
    (oracle : {ι : Type u} → FieldQuery F ι → ι) :
    ∀ (n : ℕ) (f : Fin n → FreeM (FieldQuery F) α),
      (∀ i, NoDivZero oracle (f i)) → NoDivZero oracle (tabulateFin n f)
  | 0, _, _ => noDivZero_pure oracle _
  | n + 1, f, hf =>
    noDivZero_bind oracle (hf 0) <|
      noDivZero_bind oracle (noDivZero_tabulateFin oracle n (fun i ↦ f i.succ) fun i ↦ hf i.succ) <|
        noDivZero_pure oracle _

/-- Run `f` sequentially on every element of a list `l : List κ` (where `κ : Type`). -/
@[expose] def mapMList {κ : Type} {α : Type u} (f : κ → FreeM Q α) : List κ → FreeM Q (List α)
  | [] => pure []
  | a :: l => do
    let y ← f a
    let ys ← mapMList f l
    return y :: ys

theorem eval_mapMList {κ : Type} {α : Type u} (oracle : {ι : Type u} → Q ι → ι)
    (f : κ → FreeM Q α) :
    ∀ l : List κ, (mapMList f l).eval oracle = l.map fun x ↦ (f x).eval oracle
  | [] => rfl
  | a :: l => by
    simp only [mapMList, FreeM.eval_bind, FreeM.eval_pure, eval_mapMList oracle f l, List.map_cons]

theorem countQueries_mapMList {κ : Type} {α : Type u} (oracle : {ι : Type u} → Q ι → ι)
    (f : κ → FreeM Q α) :
    ∀ l : List κ,
      (mapMList f l).countQueries oracle = (l.map fun x ↦ (f x).countQueries oracle).sum
  | [] => rfl
  | a :: l => by
    simp only [mapMList, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      countQueries_mapMList oracle f l, List.map_cons, List.sum_cons]

theorem noDivZero_mapMList {F : Type u} [Zero F] {κ : Type} {α : Type u}
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (f : κ → FreeM (FieldQuery F) α) :
    ∀ l : List κ, (∀ x ∈ l, NoDivZero oracle (f x)) → NoDivZero oracle (mapMList f l)
  | [], _ => noDivZero_pure oracle _
  | a :: l, hf =>
    noDivZero_bind oracle (hf a (List.mem_cons_self ..)) <|
      noDivZero_bind oracle
        (noDivZero_mapMList oracle f l fun x hx ↦ hf x (List.mem_cons_of_mem a hx)) <|
          noDivZero_pure oracle _

private theorem lookup_zip_map_of_mem {κ : Type} {α : Type u} [DecidableEq κ]
    (g : κ → α) : ∀ {dom : List κ} {k : κ}, k ∈ dom →
      (dom.zip (dom.map g)).lookup k = some (g k)
  | [], _, hk => by simp at hk
  | a :: dom, k, hk => by
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    by_cases hka : k = a
    · subst hka
      simp
    · rw [beq_false_of_ne hka]
      exact lookup_zip_map_of_mem g ((List.mem_cons.mp hk).resolve_left hka)

private theorem lookup_zip_map_of_not_mem {κ : Type} {α : Type u} [DecidableEq κ]
    (g : κ → α) : ∀ {dom : List κ} {k : κ}, k ∉ dom →
      (dom.zip (dom.map g)).lookup k = none
  | [], _, _ => rfl
  | a :: dom, k, hk => by
    rw [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    have hka : k ≠ a := fun h ↦ hk (h ▸ List.mem_cons_self ..)
    rw [beq_false_of_ne hka]
    exact lookup_zip_map_of_not_mem g fun h ↦ hk (List.mem_cons_of_mem a h)

/-- Tabulate a `FreeM` computation `f` over a finite list of keys `dom`, returning a lookup
function that equals `(f k).eval oracle` on `dom` and `0` outside `dom`. -/
@[expose] def tabulateList {κ : Type} {α : Type u} [DecidableEq κ] [Zero α]
    (dom : List κ) (f : κ → FreeM Q α) : FreeM Q (κ → α) := do
  let vals ← mapMList f dom
  let tbl := dom.zip vals
  return fun k ↦ (tbl.lookup k).getD 0

theorem eval_tabulateList_of_mem {κ : Type} {α : Type u} [DecidableEq κ] [Zero α]
    (oracle : {ι : Type u} → Q ι → ι) (dom : List κ) (f : κ → FreeM Q α)
    {k : κ} (hk : k ∈ dom) :
    (tabulateList dom f).eval oracle k = (f k).eval oracle := by
  simp only [tabulateList, FreeM.eval_bind, FreeM.eval_pure, eval_mapMList]
  rw [lookup_zip_map_of_mem (fun x ↦ (f x).eval oracle) hk]
  rfl

theorem eval_tabulateList_of_not_mem {κ : Type} {α : Type u} [DecidableEq κ] [Zero α]
    (oracle : {ι : Type u} → Q ι → ι) (dom : List κ) (f : κ → FreeM Q α)
    {k : κ} (hk : k ∉ dom) :
    (tabulateList dom f).eval oracle k = 0 := by
  simp only [tabulateList, FreeM.eval_bind, FreeM.eval_pure, eval_mapMList]
  rw [lookup_zip_map_of_not_mem (fun x ↦ (f x).eval oracle) hk]
  rfl

theorem countQueries_tabulateList {κ : Type} {α : Type u} [DecidableEq κ] [Zero α]
    (oracle : {ι : Type u} → Q ι → ι) (dom : List κ) (f : κ → FreeM Q α) :
    (tabulateList dom f).countQueries oracle =
      (dom.map fun k ↦ (f k).countQueries oracle).sum := by
  simp [tabulateList, countQueries_mapMList]

theorem countQueries_tabulateList_le {κ : Type} {α : Type u} [DecidableEq κ] [Zero α]
    (oracle : {ι : Type u} → Q ι → ι) (dom : List κ) (f : κ → FreeM Q α) (B : ℕ)
    (hB : ∀ k ∈ dom, (f k).countQueries oracle ≤ B) :
    (tabulateList dom f).countQueries oracle ≤ dom.length * B := by
  rw [countQueries_tabulateList]
  induction dom with
  | nil => simp
  | cons a dom ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have hrest := ih fun k hk ↦ hB k (List.mem_cons_of_mem a hk)
    calc (f a).countQueries oracle + (dom.map fun k ↦ (f k).countQueries oracle).sum
        ≤ B + dom.length * B := Nat.add_le_add ha hrest
      _ = (dom.length + 1) * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem noDivZero_tabulateList {F : Type u} [Zero F] {κ : Type} {α : Type u}
    [DecidableEq κ] [Zero α] (oracle : {ι : Type u} → FieldQuery F ι → ι)
    (dom : List κ) (f : κ → FreeM (FieldQuery F) α)
    (hf : ∀ k ∈ dom, NoDivZero oracle (f k)) :
    NoDivZero oracle (tabulateList dom f) :=
  noDivZero_bind oracle (noDivZero_mapMList oracle f dom hf) (noDivZero_pure oracle _)

theorem mapMList_congr {κ : Type} {α : Type u} {f₁ f₂ : κ → FreeM Q α} :
    ∀ {l : List κ}, (∀ x ∈ l, f₁ x = f₂ x) → mapMList f₁ l = mapMList f₂ l
  | [], _ => rfl
  | a :: l, h => by
    dsimp only [mapMList]
    rw [h a (List.mem_cons_self ..), mapMList_congr fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

theorem tabulateList_congr {κ : Type} {α : Type u} [DecidableEq κ] [Zero α]
    (dom : List κ) {f₁ f₂ : κ → FreeM Q α} (h : ∀ k ∈ dom, f₁ k = f₂ k) :
    tabulateList dom f₁ = tabulateList dom f₂ := by
  dsimp only [tabulateList]
  rw [mapMList_congr h]

/-- Sequential left fold in `FreeM` over a `List κ` (`κ : Type`). -/
@[expose] def foldlMList {κ : Type} {α : Type u} (step : α → κ → FreeM Q α) :
    List κ → α → FreeM Q α
  | [], acc => pure acc
  | c :: l, acc => do
    let acc' ← step acc c
    foldlMList step l acc'

@[simp] theorem foldlMList_nil {κ : Type} {α : Type u} (step : α → κ → FreeM Q α) (acc : α) :
    foldlMList step [] acc = pure acc := rfl

@[simp] theorem foldlMList_cons {κ : Type} {α : Type u} (step : α → κ → FreeM Q α)
    (c : κ) (l : List κ) (acc : α) :
    foldlMList step (c :: l) acc = step acc c >>= foldlMList step l := rfl

theorem foldlMList_singleton {κ : Type} {α : Type u} (step : α → κ → FreeM Q α)
    (c : κ) (acc : α) :
    foldlMList step [c] acc = step acc c := by
  simp [foldlMList]

theorem foldlMList_append {κ : Type} {α : Type u} (step : α → κ → FreeM Q α) :
    ∀ (l₁ l₂ : List κ) (acc : α),
      foldlMList step (l₁ ++ l₂) acc = foldlMList step l₁ acc >>= foldlMList step l₂
  | [], _, _ => by simp
  | a :: l₁, l₂, acc => by
    simp only [List.cons_append, foldlMList_cons, bind_assoc]
    congr 1
    funext x
    exact foldlMList_append step l₁ l₂ x

theorem eval_foldlMList {κ : Type} {α : Type u} (oracle : {ι : Type u} → Q ι → ι)
    (step : α → κ → FreeM Q α) (g : α → κ → α)
    (hstep : ∀ acc c, (step acc c).eval oracle = g acc c) :
    ∀ (l : List κ) (acc : α), (foldlMList step l acc).eval oracle = l.foldl g acc
  | [], _ => rfl
  | c :: l, acc => by
    simp only [foldlMList, FreeM.eval_bind, hstep, List.foldl_cons,
      eval_foldlMList oracle step g hstep l]

theorem countQueries_foldlMList_le {κ : Type} {α : Type u} (oracle : {ι : Type u} → Q ι → ι)
    (step : α → κ → FreeM Q α) (B : ℕ)
    (hstep : ∀ acc c, (step acc c).countQueries oracle ≤ B) :
    ∀ (l : List κ) (acc : α), (foldlMList step l acc).countQueries oracle ≤ l.length * B
  | [], _ => by simp [foldlMList]
  | c :: l, acc => by
    simp only [foldlMList, FreeM.countQueries_bind, List.length_cons]
    have h1 := hstep acc c
    have h2 := countQueries_foldlMList_le oracle step B hstep l ((step acc c).eval oracle)
    calc (step acc c).countQueries oracle +
            (foldlMList step l ((step acc c).eval oracle)).countQueries oracle
        ≤ B + l.length * B := Nat.add_le_add h1 h2
      _ = (l.length + 1) * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem noDivZero_foldlMList {F : Type u} [Zero F] {κ : Type} {α : Type u}
    (oracle : {ι : Type u} → FieldQuery F ι → ι) (step : α → κ → FreeM (FieldQuery F) α) :
    ∀ (l : List κ) (acc : α),
      (∀ (a : α) (c : κ), c ∈ l → NoDivZero oracle (step a c)) →
      NoDivZero oracle (foldlMList step l acc)
  | [], _, _ => noDivZero_pure oracle _
  | c :: l, acc, hstep =>
    noDivZero_bind oracle (hstep acc c (List.mem_cons_self ..)) <|
      noDivZero_foldlMList oracle step l _ fun a x hx ↦ hstep a x (List.mem_cons_of_mem c hx)

end Combinators

/-! ### Filtered dot-product program -/

/-- Compute the filtered dot product `∑ i ∈ Fin m with p i, a i * b i` in `FreeM (FieldQuery F)`
without touching `a i` or `b i` whenever `p i = false`. -/
@[expose] def dotFilterProg {F : Type u} [Zero F] :
    (m : ℕ) → (Fin m → Bool) → (Fin m → F) → (Fin m → F) → FreeM (FieldQuery F) F
  | 0, _, _, _ => pure 0
  | m + 1, p, a, b => do
    let rest ← dotFilterProg m (fun i ↦ p i.succ) (fun i ↦ a i.succ) (fun i ↦ b i.succ)
    if p 0 then
      let prod ← FieldQuery.doMul (a 0) (b 0)
      FieldQuery.doAdd prod rest
    else
      pure rest

theorem eval_dotFilterProg {F : Type u} [CommSemiring F] [Sub F] [Div F] :
    ∀ (m : ℕ) (p : Fin m → Bool) (a b : Fin m → F),
      (dotFilterProg m p a b).eval FieldQuery.honest =
        ∑ i : Fin m, if p i then a i * b i else 0
  | 0, _, _, _ => by simp [dotFilterProg]
  | m + 1, p, a, b => by
    rw [Fin.sum_univ_succ]
    by_cases h0 : p 0 = true
    · simp only [dotFilterProg, FreeM.eval_bind, h0, ↓reduceIte, FieldQuery.doMul,
        FieldQuery.doAdd, FreeM.eval_lift, FieldQuery.honest_mul, FieldQuery.honest_add,
        eval_dotFilterProg m]
    · have h0f : p 0 = false := Bool.eq_false_iff.mpr h0
      simp only [dotFilterProg, FreeM.eval_bind, h0f, Bool.false_eq_true, ↓reduceIte,
        FreeM.eval_pure, zero_add, eval_dotFilterProg m]

theorem countQueries_dotFilterProg_le {F : Type u} [Zero F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) :
    ∀ (m : ℕ) (p : Fin m → Bool) (a b : Fin m → F),
      (dotFilterProg m p a b).countQueries oracle ≤ 2 * m
  | 0, _, _, _ => by simp [dotFilterProg]
  | m + 1, p, a, b => by
    have ih := countQueries_dotFilterProg_le oracle m
      (fun i ↦ p i.succ) (fun i ↦ a i.succ) (fun i ↦ b i.succ)
    cases h0 : p 0
    · simp only [dotFilterProg, FreeM.countQueries_bind, h0, Bool.false_eq_true, ↓reduceIte,
        FreeM.countQueries_pure, add_zero]
      omega
    · simp only [dotFilterProg, FreeM.countQueries_bind, h0, ↓reduceIte, FieldQuery.doMul,
        FieldQuery.doAdd, FreeM.countQueries_lift]
      omega

theorem noDivZero_dotFilterProg {F : Type u} [Zero F]
    (oracle : {ι : Type u} → FieldQuery F ι → ι) :
    ∀ (m : ℕ) (p : Fin m → Bool) (a b : Fin m → F),
      NoDivZero oracle (dotFilterProg m p a b)
  | 0, _, _, _ => noDivZero_pure oracle _
  | m + 1, p, a, b => by
    refine noDivZero_bind oracle (noDivZero_dotFilterProg oracle m _ _ _) ?_
    cases p 0
    · exact noDivZero_pure oracle _
    · exact noDivZero_bind oracle (noDivZero_doMul oracle _ _) (noDivZero_doAdd oracle _ _)

theorem dotFilterProg_congr {F : Type u} [Zero F] :
    ∀ (m : ℕ) (p : Fin m → Bool) {a₁ a₂ b₁ b₂ : Fin m → F},
      (∀ i, p i = true → a₁ i = a₂ i) →
      (∀ i, p i = true → b₁ i = b₂ i) →
      dotFilterProg m p a₁ b₁ = dotFilterProg m p a₂ b₂
  | 0, _, _, _, _, _, _, _ => rfl
  | m + 1, p, a₁, a₂, b₁, b₂, ha, hb => by
    dsimp only [dotFilterProg]
    rw [dotFilterProg_congr m (fun i ↦ p i.succ)
      (fun i hi ↦ ha i.succ hi) (fun i hi ↦ hb i.succ hi)]
    cases h0 : p 0
    · rfl
    · simp only [ha 0 h0, hb 0 h0]

end Papers.arxiv_2507_00196
