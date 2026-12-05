module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ModelCheckingEnv
public import Papers.arxiv_2502_12939.ModelCheckingPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Slide Environment Lookup (`ModelCheckingLookup`)

This module verifies the `O((x + 1) · (|rtEnv| + D))` sliding-packet variable lookup over the
runtime environment `rtEnvTape A hdrEndPos s₀ qs`:

* `slideLookupOver`: slides `[.qStart, uOne^x, .qEnd]` left across an optional clean trailer `tr`
  (ending in `stopSym`, e.g. `.envEnd` when `tr = []` or `.idxEnd` when a scratch block follows
  `.envEnd`) and `rtEnvList s₀ qs` right-to-left (rightmost-wins = `envLookup (s₀ ++ qs) x`),
  marks the matching entry's `.valTok` as `.valHit` iff bound, slides back and erases the packet,
  halting at `stopSym` with `tr` intact.
* `slideLookup`: specialization `slideLookupOver .envEnd` for empty trailer.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Unified Runtime Entry Representation -/

/-- Token block for one runtime environment entry (`isQuant = false` for static `s₀`, `true` for
an active quantifier frame). -/
@[expose] def envEntryTokens {m : ℕ} (isQuant : Bool) (x : ℕ) (a : Fin m) : List MCAlpha :=
  if isQuant then rtQuantFrame x a
  else [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
    [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false)

@[simp] theorem envEntryTokens_true {m : ℕ} (x : ℕ) (a : Fin m) :
    envEntryTokens true x a = rtQuantFrame x a := rfl

@[simp] theorem envEntryTokens_false {m : ℕ} (x : ℕ) (a : Fin m) :
    envEntryTokens false x a =
      [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
        [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false) := rfl

theorem envEntryTokens_eq {m : ℕ} (isQuant : Bool) (x : ℕ) (a : Fin m) :
    envEntryTokens isQuant x a =
      if isQuant then rtQuantFrame x a
      else [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
        [.tok .valTok false] ++ List.replicate a.val (.tok .uOne false) := rfl

/-- Same as `envEntryTokens`, except `.tok .valTok false` is replaced by `.sym .valHit`. -/
@[expose] def envEntryHitTokens {m : ℕ} (isQuant : Bool) (x : ℕ) (a : Fin m) : List MCAlpha :=
  if isQuant then
    [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
    [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++
    [.sym .qRem] ++ List.replicate (m - 1 - a.val) (.tok .uOne false)
  else
    [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
    [.sym .valHit] ++ List.replicate a.val (.tok .uOne false)

@[simp] theorem envEntryHitTokens_true {m : ℕ} (x : ℕ) (a : Fin m) :
    envEntryHitTokens true x a =
      [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
      [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++
      [.sym .qRem] ++ List.replicate (m - 1 - a.val) (.tok .uOne false) := rfl

@[simp] theorem envEntryHitTokens_false {m : ℕ} (x : ℕ) (a : Fin m) :
    envEntryHitTokens false x a =
      [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
      [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) := rfl

theorem envEntryHitTokens_eq {m : ℕ} (isQuant : Bool) (x : ℕ) (a : Fin m) :
    envEntryHitTokens isQuant x a =
      if isQuant then
        [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
        [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++
        [.sym .qRem] ++ List.replicate (m - 1 - a.val) (.tok .uOne false)
      else
        [.tok .bindTok false] ++ List.replicate x (.tok .uOne false) ++
        [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) := rfl

/-- Flattened token list of a sequence of runtime entries. -/
@[expose] def entriesBody {m : ℕ} (es : List (Bool × ℕ × Fin m)) : List MCAlpha :=
  (es.map fun e => envEntryTokens e.1 e.2.1 e.2.2).flatten

theorem entriesBody_eq {m : ℕ} (es : List (Bool × ℕ × Fin m)) :
    entriesBody es = (es.map fun e => envEntryTokens e.1 e.2.1 e.2.2).flatten := rfl

/-- Rightmost-wins hit-marking over `es`: replaces `.valTok` with `.valHit` in the rightmost entry
whose variable equals `x` (leaves `es` unchanged if `x` is unbound). -/
@[expose] def entriesMarkHit {m : ℕ} : List (Bool × ℕ × Fin m) → ℕ → List MCAlpha
  | [], _ => []
  | e :: rest, x =>
    match envLookup (rest.map Prod.snd) x with
    | some _ => envEntryTokens e.1 e.2.1 e.2.2 ++ entriesMarkHit rest x
    | none =>
      if e.2.1 = x then envEntryHitTokens e.1 e.2.1 e.2.2 ++ entriesBody rest
      else envEntryTokens e.1 e.2.1 e.2.2 ++ entriesBody rest

@[simp] theorem entriesMarkHit_nil {m : ℕ} (x : ℕ) : entriesMarkHit (m := m) [] x = [] := rfl

theorem entriesMarkHit_cons {m : ℕ} (e : Bool × ℕ × Fin m) (rest : List (Bool × ℕ × Fin m))
    (x : ℕ) :
    entriesMarkHit (e :: rest) x =
      match envLookup (rest.map Prod.snd) x with
      | some _ => envEntryTokens e.1 e.2.1 e.2.2 ++ entriesMarkHit rest x
      | none =>
        if e.2.1 = x then envEntryHitTokens e.1 e.2.1 e.2.2 ++ entriesBody rest
        else envEntryTokens e.1 e.2.1 e.2.2 ++ entriesBody rest := rfl

/-- Runtime environment list for `s₀ ++ qs` with the rightmost binding of `x` marked `.valHit`. -/
@[expose] def rtEnvEntries {m : ℕ} (s₀ qs : List (ℕ × Fin m)) : List (Bool × ℕ × Fin m) :=
  (s₀.map fun p => (false, p)) ++ (qs.map fun p => (true, p))

/-- Runtime environment tape with the rightmost binding of `x` (if any) marked `.valHit`. -/
@[expose] def rtEnvHitTape (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) (x : ℕ) : ℤ → MCAlpha :=
  tapePatch A (hdrEndPos + 1)
    ([.sym .envWorkStart] ++ entriesMarkHit (rtEnvEntries s₀ qs) x ++ [.sym .envEnd])

theorem rtEnvHitTape_eq (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) (x : ℕ) :
    rtEnvHitTape A hdrEndPos s₀ qs x =
      tapePatch A (hdrEndPos + 1)
        ([.sym .envWorkStart] ++ entriesMarkHit (rtEnvEntries s₀ qs) x ++ [.sym .envEnd]) := rfl

theorem entriesBody_nil {m : ℕ} : entriesBody (m := m) [] = [] := rfl

theorem entriesBody_cons {m : ℕ} (e : Bool × ℕ × Fin m) (es : List (Bool × ℕ × Fin m)) :
    entriesBody (e :: es) = envEntryTokens e.1 e.2.1 e.2.2 ++ entriesBody es := rfl

theorem entriesBody_append {m : ℕ} (es₁ es₂ : List (Bool × ℕ × Fin m)) :
    entriesBody (es₁ ++ es₂) = entriesBody es₁ ++ entriesBody es₂ := by
  simp [entriesBody]

theorem rtEnvEntries_snd {m : ℕ} (s₀ qs : List (ℕ × Fin m)) :
    (rtEnvEntries s₀ qs).map Prod.snd = s₀ ++ qs := by
  simp [rtEnvEntries, Function.comp_def]

private theorem envLookup_cons {m : ℕ} (p : ℕ × Fin m) (rest : List (ℕ × Fin m)) (x : ℕ) :
    envLookup (p :: rest) x =
      match envLookup rest x with
      | some b => some b
      | none => if p.1 = x then some p.2 else none := by
  have h1 : p :: rest = ([] ++ [p]) ++ rest := rfl
  rw [h1, envLookup_append]
  cases envLookup rest x with
  | some b => rfl
  | none =>
    rw [envLookup_snoc]
    by_cases h : x = p.1
    · subst h; simp
    · have h' : p.1 ≠ x := fun hc => h hc.symm
      simp [h, h', Function.update_of_ne]

theorem entriesMarkHit_snoc {m : ℕ} (es : List (Bool × ℕ × Fin m)) (e : Bool × ℕ × Fin m) (x : ℕ) :
    entriesMarkHit (es ++ [e]) x =
      if e.2.1 = x then entriesBody es ++ envEntryHitTokens e.1 e.2.1 e.2.2
      else entriesMarkHit es x ++ envEntryTokens e.1 e.2.1 e.2.2 := by
  induction es with
  | nil =>
    simp only [List.nil_append, entriesMarkHit, List.map_nil, envLookup_nil, entriesBody_nil,
      List.append_nil]
  | cons a rest ih =>
    simp only [List.cons_append, entriesMarkHit, List.map_append, List.map_cons, List.map_nil,
      envLookup_append]
    have heSingle : envLookup [e.2] x = if e.2.1 = x then some e.2.2 else none := by
      rw [envLookup_cons, envLookup_nil]
    rw [heSingle]
    by_cases hex : e.2.1 = x
    · simp only [hex, ↓reduceIte, entriesBody_cons, List.append_assoc]
      rw [ih]; simp [hex]
    · simp only [hex, ↓reduceIte]
      cases hlook : envLookup (rest.map Prod.snd) x with
      | some b =>
        simp only [ih, hex, ↓reduceIte, List.append_assoc]
      | none =>
        have hbodySnoc : entriesBody (rest ++ [e]) =
            entriesBody rest ++ envEntryTokens e.1 e.2.1 e.2.2 := by
          simp [entriesBody_append, entriesBody_cons, entriesBody_nil]
        split_ifs <;> simp [hbodySnoc, List.append_assoc]

theorem entriesMarkHit_eq_body_of_none {m : ℕ} (es : List (Bool × ℕ × Fin m)) (x : ℕ)
    (h : envLookup (es.map Prod.snd) x = none) :
    entriesMarkHit es x = entriesBody es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, envLookup_cons] at h
    cases hr : envLookup (rest.map Prod.snd) x with
    | some b => rw [hr] at h; cases h
    | none =>
      rw [hr] at h
      have hne : e.2.1 ≠ x := by intro hc; simp [hc] at h
      simp [entriesMarkHit, hr, hne, entriesBody_cons]

theorem entriesMarkHit_length {m : ℕ} (es : List (Bool × ℕ × Fin m)) (x : ℕ) :
    (entriesMarkHit es x).length = (entriesBody es).length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have hlenHit : (envEntryHitTokens e.1 e.2.1 e.2.2).length =
        (envEntryTokens e.1 e.2.1 e.2.2).length := by
      cases e.1 <;> simp [envEntryHitTokens, envEntryTokens, rtQuantFrame_eq]
    simp only [entriesMarkHit, entriesBody_cons]
    cases envLookup (rest.map Prod.snd) x with
    | some _ => simp [ih]
    | none => split_ifs <;> simp [hlenHit]

theorem rtEnvBody_eq_entriesBody {m : ℕ} (s₀ qs : List (ℕ × Fin m)) :
    rtEnvBody s₀ qs = entriesBody (rtEnvEntries s₀ qs) := by
  dsimp only [rtEnvEntries]
  rw [entriesBody_append]
  simp only [rtEnvBody_eq, entriesBody, List.map_map, Function.comp_def, envEntryTokens,
    Bool.false_eq_true, ↓reduceIte]
  congr 1
  induction s₀ with
  | nil => rfl
  | cons p rest ih =>
    simp only [rtStaticEnv_eq, encodeEnv_eq, List.map_cons, List.flatten_cons, List.map_append,
      encodeUnary_eq_replicate, List.map_replicate, List.append_assoc, List.cons_append,
      List.nil_append] at ih ⊢
    rw [ih]

theorem rtEnvHitTape_eq_of_none (A : ℤ → MCAlpha) (hdrEndPos : ℤ) {m : ℕ}
    (s₀ qs : List (ℕ × Fin m)) {x : ℕ} (h : envLookup (s₀ ++ qs) x = none) :
    rtEnvHitTape A hdrEndPos s₀ qs x = rtEnvTape A hdrEndPos s₀ qs := by
  dsimp only [rtEnvHitTape, rtEnvTape_eq, rtEnvList_eq]
  rw [entriesMarkHit_eq_body_of_none _ _ (by rw [rtEnvEntries_snd]; exact h),
    ← rtEnvBody_eq_entriesBody]

theorem envEntryTokens_mem {m : ℕ} {q : Bool} {y : ℕ} {b : Fin m} {g : MCAlpha}
    (hg : g ∈ envEntryTokens q y b) :
    g = .tok .bindTok false ∨ g = .tok .valTok false ∨
    g = .tok .uOne false ∨ g = .sym .qRem := by
  cases q with
  | true => exact rtQuantFrame_mem hg
  | false =>
    simp only [envEntryTokens, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_replicate] at hg
    rcases hg with (((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) <;> simp

theorem envEntryHitTokens_mem {m : ℕ} {q : Bool} {y : ℕ} {b : Fin m} {g : MCAlpha}
    (hg : g ∈ envEntryHitTokens q y b) :
    g = .tok .bindTok false ∨ g = .sym .valHit ∨
    g = .tok .uOne false ∨ g = .sym .qRem := by
  cases q with
  | true =>
    simp only [envEntryHitTokens, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_replicate] at hg
    rcases hg with (((((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) <;> simp
  | false =>
    simp only [envEntryHitTokens, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_replicate] at hg
    rcases hg with (((rfl | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) <;> simp

theorem entriesBody_mem {m : ℕ} {es : List (Bool × ℕ × Fin m)} {g : MCAlpha}
    (hg : g ∈ entriesBody es) :
    g = .tok .bindTok false ∨ g = .tok .valTok false ∨
    g = .tok .uOne false ∨ g = .sym .qRem := by
  simp only [entriesBody, List.mem_flatten, List.mem_map] at hg
  rcases hg with ⟨_, ⟨e, _, rfl⟩, h⟩
  exact envEntryTokens_mem h

theorem entriesMarkHit_mem {m : ℕ} {es : List (Bool × ℕ × Fin m)} {x : ℕ} {g : MCAlpha}
    (hg : g ∈ entriesMarkHit es x) :
    g = .tok .bindTok false ∨ g = .tok .valTok false ∨ g = .sym .valHit ∨
    g = .tok .uOne false ∨ g = .sym .qRem := by
  induction es with
  | nil => simp [entriesMarkHit] at hg
  | cons e rest ih =>
    simp only [entriesMarkHit] at hg
    cases hlook : envLookup (rest.map Prod.snd) x with
    | some _ =>
      rw [hlook] at hg
      rcases List.mem_append.mp hg with h1 | h2
      · rcases envEntryTokens_mem h1 with h | h | h | h <;> simp [h]
      · exact ih h2
    | none =>
      rw [hlook] at hg
      split_ifs at hg
      · rcases List.mem_append.mp hg with h1 | h2
        · rcases envEntryHitTokens_mem h1 with h | h | h | h <;> simp [h]
        · rcases entriesBody_mem h2 with h | h | h | h <;> simp [h]
      · rcases List.mem_append.mp hg with h1 | h2
        · rcases envEntryTokens_mem h1 with h | h | h | h <;> simp [h]
        · rcases entriesBody_mem h2 with h | h | h | h <;> simp [h]

/-- Exact split of `entriesMarkHit es x` around the unique `.valHit` when `envLookup` returns
`some a`. -/
theorem entriesMarkHit_split_of_some {m : ℕ} (es : List (Bool × ℕ × Fin m)) {x : ℕ} {a : Fin m}
    (h : envLookup (es.map Prod.snd) x = some a) :
    ∃ (pref suf : List MCAlpha),
      entriesMarkHit es x =
        pref ++ [.sym .valHit] ++ List.replicate a.val (.tok .uOne false) ++ suf ∧
      (∀ g ∈ pref, g ≠ .sym .valHit) ∧
      (∀ g ∈ suf, g ≠ .sym .valHit) ∧
      (∀ g, suf.head? = some g → g ≠ .tok .uOne false) := by
  induction es with
  | nil => simp [envLookup_nil] at h
  | cons e rest ih =>
    simp only [List.map_cons, envLookup_cons] at h
    cases hr : envLookup (rest.map Prod.snd) x with
    | some b =>
      rw [hr] at h
      have hba : b = a := Option.some.inj h
      subst hba
      obtain ⟨pref, suf, heq, hp, hs, hhd⟩ := ih hr
      refine ⟨envEntryTokens e.1 e.2.1 e.2.2 ++ pref, suf, ?_, ?_, hs, hhd⟩
      · simp [entriesMarkHit, hr, heq, List.append_assoc]
      · intro g hg
        rcases List.mem_append.mp hg with h1 | h2
        · rcases envEntryTokens_mem h1 with h' | h' | h' | h' <;> (rw [h']; simp)
        · exact hp g h2
    | none =>
      rw [hr] at h
      by_cases hex : e.2.1 = x
      · simp only [hex, ↓reduceIte, Option.some.injEq] at h
        subst h
        cases hq : e.1 with
        | true =>
          refine ⟨[.tok .bindTok false] ++ List.replicate e.2.1 (.tok .uOne false),
            [.sym .qRem] ++ List.replicate (m - 1 - e.2.2.val) (.tok .uOne false) ++
              entriesBody rest, ?_, ?_, ?_, ?_⟩
          · simp [entriesMarkHit, hr, hex, envEntryHitTokens, hq, List.append_assoc]
          · intro g hg
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_replicate] at hg
            rcases hg with rfl | ⟨_, rfl⟩ <;> simp
          · intro g hg
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_replicate] at hg
            rcases hg with (rfl | ⟨_, rfl⟩) | h2
            · simp
            · simp
            · rcases entriesBody_mem h2 with h' | h' | h' | h' <;> (rw [h']; simp)
          · intro g hg
            simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hg
            rw [← hg]; simp
        | false =>
          refine ⟨[.tok .bindTok false] ++ List.replicate e.2.1 (.tok .uOne false),
            entriesBody rest, ?_, ?_, ?_, ?_⟩
          · simp [entriesMarkHit, hr, hex, envEntryHitTokens, hq, List.append_assoc]
          · intro g hg
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_replicate] at hg
            rcases hg with rfl | ⟨_, rfl⟩ <;> simp
          · intro g hg
            rcases entriesBody_mem hg with h' | h' | h' | h' <;> (rw [h']; simp)
          · intro g hg
            cases rest with
            | nil => simp [entriesBody] at hg
            | cons e' rest' =>
              cases h1 : e'.1 <;>
                (simp only [entriesBody_cons, envEntryTokens, h1, rtQuantFrame_eq, ↓reduceIte,
                  Bool.false_eq_true, List.cons_append, List.head?_cons, Option.some.injEq] at hg;
                 rw [← hg]; simp)
      · simp [hex] at h

theorem envEntryTokens_tail {m : ℕ} (q : Bool) (y : ℕ) (b : Fin m) :
    ∃ tail : List MCAlpha,
      envEntryTokens q y b = .tok .bindTok false :: tail ∧
      tail = List.replicate y (.tok .uOne false) ++ [.tok .valTok false] ++
        (if q then List.replicate b.val (.tok .uOne false) ++ [.sym .qRem] ++
          List.replicate (m - 1 - b.val) (.tok .uOne false)
         else List.replicate b.val (.tok .uOne false)) ∧
      (∀ g ∈ tail, g ≠ .tok .bindTok false ∧ g ≠ .sym .envWorkStart ∧ g ≠ .sym .qStart) := by
  cases q with
  | true =>
    refine ⟨List.replicate y (.tok .uOne false) ++ [.tok .valTok false] ++
      (List.replicate b.val (.tok .uOne false) ++ [.sym .qRem] ++
        List.replicate (m - 1 - b.val) (.tok .uOne false)),
      by simp [envEntryTokens, rtQuantFrame_eq, List.append_assoc], by simp, ?_⟩
    intro g hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hg
    rcases hg with ((⟨_, rfl⟩ | rfl) | ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩)) <;> simp
  | false =>
    refine ⟨List.replicate y (.tok .uOne false) ++ [.tok .valTok false] ++
      List.replicate b.val (.tok .uOne false),
      by simp [envEntryTokens, List.append_assoc], by simp, ?_⟩
    intro g hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hg
    rcases hg with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> simp

/-! ### Part 2: Program Definitions -/

private abbrev slideLookupBind : SymProg MCAlpha :=
  (SymProg.scanL (symEq (.sym .qStart))).seq <|
  cmpPacketWithBind.seq <|
  (SymProg.scanR (symEq (.tok .bindTok false))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).seq <|
  SymProg.ite (symEq (.sym .valHit))
    SymProg.nop
    (SymProg.scanL (symEq (.sym .qStart)))

private abbrev slideLookupNotStart : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  slidePacketLeft.seq <|
  (SymProg.scanR (symEq (.sym .qEnd))).seq <|
  (SymProg.move .left).seq <|
  SymProg.ite (symEq (.tok .bindTok false))
    slideLookupBind
    (SymProg.scanL (symEq (.sym .qStart)))

private abbrev slideLookupStep : SymProg MCAlpha :=
  (SymProg.move .right).seq <|
  SymProg.ite (symEq (.sym .envWorkStart)) SymProg.nop slideLookupNotStart

private abbrev slideReturnStep : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .qEnd))).seq <|
  (SymProg.move .left).seq <|
  SymProg.ite (symEq MCAlpha.blank)
    SymProg.nop
    ((SymProg.scanL (symEq (.sym .qStart))).seq slidePacketRight)

/-- Generalized sliding-packet lookup: starts on `.qStart` of `packetList x` placed immediately
after `[.envWorkStart] ++ body ++ [.envEnd] ++ tr` (where the last symbol of `[.envEnd] ++ tr` is
`.sym stopSym`), marks the rightmost matching `(x, a)` entry's `.valTok` as `.valHit` (if any),
restores the runtime environment and `tr`, erases the packet, and halts at `stopSym`. -/
def slideLookupOver (stopSym : MCSym) : SymProg MCAlpha :=
  (SymProg.loop (symEq (.sym .qStart)) slideLookupStep).seq <|
  (SymProg.ite (symEq (.sym .envWorkStart))
    (SymProg.move .left)
    (SymProg.scanL (symEq (.sym .qStart)))).seq <|
  (SymProg.loop (symEq (.sym .qStart)) slideReturnStep).seq <|
  (SymProg.move .right).seq <|
  symEraseL (symEq (.sym stopSym))

/-- Sliding-packet lookup immediately after `.envEnd` (empty trailer). -/
abbrev slideLookup : SymProg MCAlpha := slideLookupOver .envEnd

/-! ### Part 3: Helper Lemmas for `slideLookup` -/

private theorem runs_scanR_qEnd_split {A : ℤ → MCAlpha} {base : ℤ} {pref suf : List MCAlpha}
    {x : ℕ} :
    let qPos := base + (pref.length : ℤ)
    (SymProg.scanR (symEq (.sym .qEnd))).Runs (splitTape A base pref suf x) qPos
      (splitTape A base pref suf x) (qPos + (x : ℤ) + 1) qPos (qPos + (x : ℤ) + 1) (x + 2) := by
  dsimp only
  set qPos := base + (pref.length : ℤ)
  have hr := SymProg.runs_scanR (symEq (.sym .qEnd)) (splitTape A base pref suf x) qPos (x + 1)
    (fun q hq => by
      rw [show qPos + (q : ℤ) = base + ((pref.length + q : ℕ) : ℤ) by simp [qPos]; omega,
        splitTape_get (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [packetList_getElem x q (by omega)]
      by_cases h0 : q = 0 <;> simp [h0, show q ≤ x by omega])
    (by rw [show qPos + ((x + 1 : ℕ) : ℤ) = base + ((pref.length + (x + 1) : ℕ) : ℤ) by
          simp [qPos]; omega,
        splitTape_get (by simp; omega), List.getElem_append_left (by simp),
        List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [packetList_getElem x (x + 1) (by omega)]; simp)
  rw [show qPos + ((x + 1 : ℕ) : ℤ) = qPos + (x : ℤ) + 1 by omega] at hr
  exact hr

private theorem runs_scanL_qStart_from_suf0 {A : ℤ → MCAlpha} {base : ℤ} {pref suf : List MCAlpha}
    {g : MCAlpha} {x : ℕ} (hg : g ≠ .sym .qStart) :
    let qPos := base + (pref.length : ℤ)
    (SymProg.scanL (symEq (.sym .qStart))).Runs (splitTape A base pref (g :: suf) x)
      (qPos + (x : ℤ) + 2) (splitTape A base pref (g :: suf) x) qPos qPos (qPos + (x : ℤ) + 2)
      (x + 3) := by
  dsimp only
  set qPos := base + (pref.length : ℤ)
  have hr := SymProg.runs_scanL (symEq (.sym .qStart)) (splitTape A base pref (g :: suf) x)
    (qPos + (x : ℤ) + 2) (x + 2)
    (fun q hq => by
      cases q with
      | zero =>
        simp only [Nat.cast_zero, sub_zero]
        rw [show qPos + (x : ℤ) + 2 =
          base + ((pref.length + (x + 2) : ℕ) : ℤ) by simp [qPos]; omega,
          splitTape_get (by simp), List.getElem_append_right (by simp)]
        simp [packetList_eq, hg]
      | succ q' =>
        set u := x + 1 - q'
        rw [show qPos + (x : ℤ) + 2 - ((q' + 1 : ℕ) : ℤ) =
              base + ((pref.length + u : ℕ) : ℤ) by simp [qPos, u]; omega,
          splitTape_get (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [packetList_getElem x u (by simp [u]; omega)]
        by_cases hu : u ≤ x
        · simp [show u ≠ 0 by simp [u]; omega, hu]
        · simp [show u ≠ 0 by simp [u]; omega, hu])
    (by rw [show qPos + (x : ℤ) + 2 - ((x + 2 : ℕ) : ℤ) = base + ((pref.length + 0 : ℕ) : ℤ) by
          simp [qPos],
        splitTape_get (by simp), List.getElem_append_left (by simp),
        List.getElem_append_right (by omega)]
        simp [packetList_eq])
  rw [show qPos + (x : ℤ) + 2 - ((x + 2 : ℕ) : ℤ) = qPos by omega] at hr
  exact hr

/-- Shifting a non-`bindTok`, non-`envWorkStart`, non-`qStart` block `mid` leftward in
`slideLookupStep` chains onto any continuation `hRest`. -/
private theorem runs_slideShiftChain {A : ℤ → MCAlpha} {base hi : ℤ} {x L : ℕ}
    (hhi : base + ((L + x + 2 : ℕ) : ℤ) ≤ hi)
    (mid pref suf : List MCAlpha) {AFin : ℤ → MCAlpha} {hFin : ℤ} {tR : ℕ}
    (hmid : ∀ g ∈ mid, g ≠ .tok .bindTok false ∧ g ≠ .sym .envWorkStart ∧ g ≠ .sym .qStart)
    (hlen : pref.length + mid.length + suf.length = L) (hpref : 0 < pref.length)
    (hRest : (SymProg.loop (symEq (.sym .qStart)) slideLookupStep).Runs
      (splitTape A base pref (mid ++ suf) x) (base + (pref.length : ℤ)) AFin hFin base hi tR) :
    ∃ t ≤ mid.length * (4 * x + 24) + tR,
      (SymProg.loop (symEq (.sym .qStart)) slideLookupStep).Runs
        (splitTape A base (pref ++ mid) suf x) (base + ((pref.length + mid.length : ℕ) : ℤ))
        AFin hFin base hi t := by
  induction mid using List.reverseRecOn generalizing suf tR with
  | nil =>
    simpa using ⟨tR, by omega, hRest⟩
  | append_singleton mid' g ih =>
    have hgNb : g ≠ .tok .bindTok false := (hmid g (by simp)).1
    have hgNs : g ≠ .sym .envWorkStart := (hmid g (by simp)).2.1
    have hgNq : g ≠ .sym .qStart := (hmid g (by simp)).2.2
    set qPos := base + ((pref.length + mid'.length + 1 : ℕ) : ℤ)
    have hT_eq : splitTape A base (pref ++ (mid' ++ [g])) suf x =
        splitTape A base ((pref ++ mid') ++ [g]) suf x := by simp [splitTape_eq, List.append_assoc]
    have hcellQ : splitTape A base ((pref ++ mid') ++ [g]) suf x qPos = .sym .qStart := by
      rw [show qPos = base + (((pref ++ mid').length + 1 : ℕ) : ℤ) by simp [qPos],
        splitTape_get (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self]
      rfl
    have hcellG : splitTape A base ((pref ++ mid') ++ [g]) suf x (qPos - 1) = g := by
      rw [show qPos - 1 = base + ((pref ++ mid').length : ℤ) by simp [qPos]; omega,
        splitTape_get (by simp)]
      simp only [List.append_assoc]
      simp [List.getElem_append_right (le_refl _)]
    have hqHi : qPos + (x : ℤ) + 1 ≤ hi := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      simp [qPos]; omega
    have h1 : (SymProg.move .right).Runs (splitTape A base ((pref ++ mid') ++ [g]) suf x) qPos
        (splitTape A base ((pref ++ mid') ++ [g]) suf x) (qPos - 1) base hi 1 := by
      have hm := SymProg.runs_move .right (splitTape A base ((pref ++ mid') ++ [g]) suf x) qPos
      simp only [KTMShift.delta_right, show qPos + -1 = qPos - 1 by omega] at hm
      exact hm.mono_band (by simp [qPos]; omega) (by omega)
    have h2 : (SymProg.move .left).Runs (splitTape A base ((pref ++ mid') ++ [g]) suf x) (qPos - 1)
        (splitTape A base ((pref ++ mid') ++ [g]) suf x) qPos base hi 1 := by
      have hm := SymProg.runs_move .left (splitTape A base ((pref ++ mid') ++ [g]) suf x) (qPos - 1)
      simp only [KTMShift.delta_left, show qPos - 1 + 1 = qPos by omega] at hm
      exact hm.mono_band (by simp [qPos]; omega) (by omega)
    obtain ⟨tSl, htSl, hSl⟩ := runs_slidePacketLeft_split (A := A) (base := base)
      (pref := pref ++ mid') (suf := suf) (g := g) (x := x)
    simp only [List.length_append] at hSl
    have hSl' := hSl.mono_band (lo' := base) (hi' := hi) (by omega) (by simp [qPos] at hqHi; omega)
    set Tnext := splitTape A base (pref ++ mid') (g :: suf) x
    set qNext := base + ((pref.length + mid'.length : ℕ) : ℤ)
    have h3 : (SymProg.scanR (symEq (.sym .qEnd))).Runs Tnext qNext Tnext
        (qNext + (x : ℤ) + 1) base hi (x + 2) := by
      have hr := runs_scanR_qEnd_split (A := A) (base := base) (pref := pref ++ mid')
        (suf := g :: suf) (x := x)
      simp only [List.length_append] at hr
      exact hr.mono_band (by omega) (by simp [qPos] at hqHi ⊢; omega)
    have h4 : (SymProg.move .left).Runs Tnext (qNext + (x : ℤ) + 1) Tnext
        (qNext + (x : ℤ) + 2) base hi 1 := by
      have hm := SymProg.runs_move .left Tnext (qNext + (x : ℤ) + 1)
      simp only [KTMShift.delta_left,
        show qNext + (x : ℤ) + 1 + 1 = qNext + (x : ℤ) + 2 by omega] at hm
      exact hm.mono_band (by simp [qNext]; omega) (by simp [qNext, qPos] at hqHi ⊢; omega)
    have hcellG' : Tnext (qNext + (x : ℤ) + 2) = g := by
      dsimp only [Tnext]
      rw [show qNext + (x : ℤ) + 2 = base + (((pref ++ mid').length + (x + 2) : ℕ) : ℤ) by
          simp [qNext]; omega,
        splitTape_get (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, packetList_length, Nat.sub_self]
      rfl
    have h5 : (SymProg.scanL (symEq (.sym .qStart))).Runs Tnext (qNext + (x : ℤ) + 2) Tnext
        qNext base hi (x + 3) := by
      have hr := runs_scanL_qStart_from_suf0 (A := A) (base := base) (pref := pref ++ mid')
        (suf := suf) (g := g) (x := x) hgNq
      simp only [List.length_append] at hr
      exact hr.mono_band (by omega) (by simp [qPos] at hqHi ⊢; omega)
    have hIb := SymProg.runs_ite_false (symEq (.tok .bindTok false)) slideLookupBind _
      (by rw [hcellG']; exact symEq_of_ne hgNb) h5
    have hIe := SymProg.runs_ite_false (symEq (.sym .envWorkStart)) SymProg.nop _
      (by rw [hcellG]; exact symEq_of_ne hgNs)
      (h2.seq (hSl'.seq (h3.seq (h4.seq (hIb.mono_band (by omega) (by omega))))))
    have hStep := h1.seq (hIe.mono_band (by omega) (by omega))
    have hRest' : (SymProg.loop (symEq (.sym .qStart)) slideLookupStep).Runs
        (splitTape A base pref (mid' ++ (g :: suf)) x) (base + (pref.length : ℤ)) AFin hFin
        base hi tR := by
      simpa [List.append_assoc] using hRest
    obtain ⟨tMid, htMid, hMid⟩ := ih (g :: suf) (fun z hz => hmid z (by simp [hz]))
      (by simp at hlen ⊢; omega) hRest'
    have hcomb := SymProg.runs_loop_step (symEq (.sym .qStart)) slideLookupStep
      (by rw [hcellQ]; simp) hStep hMid
    rw [← hT_eq] at hcomb
    have hmul : (mid'.length + 1) * (4 * x + 24) = mid'.length * (4 * x + 24) + (4 * x + 24) := by
      ring
    refine ⟨_, ?_, by
      simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.add_assoc, qPos] using
        hcomb.mono_band (lo' := base) (hi' := hi) (by omega) (by omega)⟩
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]; omega

/-- Main search phase of `slideLookup`: scans `es` right-to-left and leaves the packet at `.qStart`
at some split `(p₁, s₁)` with `p₁ ++ s₁ = [.envWorkStart] ++ entriesMarkHit es x ++ suf`. -/
private theorem runs_slideSearchPhase {A : ℤ → MCAlpha} {base hi : ℤ} {m x L : ℕ}
    (hhi : base + ((L + x + 2 : ℕ) : ℤ) ≤ hi)
    (es : List (Bool × ℕ × Fin m)) (suf : List MCAlpha)
    (hlen : 1 + (entriesBody es).length + suf.length = L) :
    ∃ (p₁ s₁ : List MCAlpha) (A1 : ℤ → MCAlpha) (h1 : ℤ) (t1 t2 : ℕ),
      p₁ ++ s₁ = [.sym .envWorkStart] ++ entriesMarkHit es x ++ suf ∧
      1 ≤ p₁.length ∧
      t1 + t2 ≤ (entriesBody es).length * (12 * x + 64) + 2 * x + 20 ∧
      (SymProg.loop (symEq (.sym .qStart)) slideLookupStep).Runs
        (splitTape A base ([.sym .envWorkStart] ++ entriesBody es) suf x)
        (base + ((1 + (entriesBody es).length : ℕ) : ℤ)) A1 h1 base hi t1 ∧
      (SymProg.ite (symEq (.sym .envWorkStart))
        (SymProg.move .left)
        (SymProg.scanL (symEq (.sym .qStart)))).Runs
        A1 h1 (splitTape A base p₁ s₁ x) (base + (p₁.length : ℤ)) base hi t2 := by
  induction es using List.reverseRecOn generalizing suf with
  | nil =>
    simp only [entriesBody_nil, List.append_nil, List.length_nil, add_zero] at hlen ⊢
    set T0 := splitTape A base [.sym .envWorkStart] suf x
    have hcellQ : T0 (base + 1) = .sym .qStart := by
      dsimp only [T0]
      rw [show base + 1 = base + ((1 : ℕ) : ℤ) by omega, splitTape_get (by simp)]
      simp [packetList_eq]
    have hcellW : T0 base = .sym .envWorkStart := by
      simpa [T0] using splitTape_get (A := A) (base := base) (pref := [.sym .envWorkStart])
        (suf := suf) (x := x) (k := 0) (by simp)
    have hm1 : (SymProg.move .right).Runs T0 (base + 1) T0 base base hi 1 := by
      have hm := SymProg.runs_move .right T0 (base + 1)
      simp only [KTMShift.delta_right, show base + 1 + -1 = base by omega] at hm
      exact hm.mono_band (by omega) (by omega)
    have hI1 := SymProg.runs_ite_true (symEq (.sym .envWorkStart)) SymProg.nop slideLookupNotStart
      (by rw [hcellW]; simp) (SymProg.runs_nop T0 base)
    have hStep := hm1.seq (hI1.mono_band (by omega) (by omega))
    have hStop := (SymProg.runs_loop_stop (symEq (.sym .qStart)) slideLookupStep T0 base
      (by rw [hcellW]; simp)).mono_band (lo' := base) (hi' := hi) (by omega) (by omega)
    have hLoop := SymProg.runs_loop_step (symEq (.sym .qStart)) slideLookupStep
      (by rw [hcellQ]; simp) hStep hStop
    have hm2 : (SymProg.move .left).Runs T0 base T0 (base + 1) base hi 1 := by
      have hm := SymProg.runs_move .left T0 base
      simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
    have hI2 := SymProg.runs_ite_true (symEq (.sym .envWorkStart)) (SymProg.move .left)
      (SymProg.scanL (symEq (.sym .qStart))) (by rw [hcellW]; simp) hm2
    exact ⟨[.sym .envWorkStart], suf, T0, base, _, _, by simp [entriesMarkHit], by simp, by omega,
      hLoop.mono_band (by omega) (by omega), hI2.mono_band (by omega) (by omega)⟩
  | append_singleton es' e ih =>
    rcases e with ⟨q, y, b⟩
    obtain ⟨tail, hEntryEq, hTailEq, hTailClean⟩ := envEntryTokens_tail q y b
    set pref0 := [.sym .envWorkStart] ++ entriesBody es'
    have hpref0_len : pref0.length = 1 + (entriesBody es').length := by simp [pref0]; omega
    have hBodyEq : entriesBody (es' ++ [(q, y, b)]) = entriesBody es' ++ envEntryTokens q y b := by
      simp [entriesBody_append, entriesBody_cons, entriesBody_nil]
    have hBodyLen : (entriesBody (es' ++ [(q, y, b)])).length =
        (entriesBody es').length + (1 + tail.length) := by
      rw [hBodyEq, hEntryEq]; simp; omega
    have hy_le : y + 1 ≤ tail.length := by
      rw [hTailEq]; simp
    -- Analyze the step at `(pref0 ++ [.bindTok], tail ++ suf)`:
    set prefB := pref0 ++ [.tok .bindTok false]
    set sufT := tail ++ suf
    set qB := base + ((pref0.length + 1 : ℕ) : ℤ)
    set q0 := base + (pref0.length : ℤ)
    have hqB_hi : qB + (x : ℤ) + 1 ≤ hi := by
      rw [hBodyLen] at hlen; simp [qB, hpref0_len]; omega
    have hcellQB : splitTape A base prefB sufT x qB = .sym .qStart := by
      rw [show qB = base + ((pref0.length + 1 : ℕ) : ℤ) from rfl,
        splitTape_get (by simp [prefB]),
        List.getElem_append_left (by simp [prefB]),
        List.getElem_append_right (by simp [prefB])]
      simp [prefB, packetList_eq]
    have hcellB : splitTape A base prefB sufT x (qB - 1) = .tok .bindTok false := by
      rw [show qB - 1 = base + (pref0.length : ℤ) by simp [qB]; omega,
        splitTape_get (by simp [prefB])]
      simp only [prefB, List.append_assoc]
      simp [List.getElem_append_right (le_refl _)]
    have hm1 : (SymProg.move .right).Runs (splitTape A base prefB sufT x) qB
        (splitTape A base prefB sufT x) (qB - 1) base hi 1 := by
      have hm := SymProg.runs_move .right (splitTape A base prefB sufT x) qB
      simp only [KTMShift.delta_right, show qB + -1 = qB - 1 by omega] at hm
      exact hm.mono_band (by simp [qB]; omega) (by omega)
    have hm2 : (SymProg.move .left).Runs (splitTape A base prefB sufT x) (qB - 1)
        (splitTape A base prefB sufT x) qB base hi 1 := by
      have hm := SymProg.runs_move .left (splitTape A base prefB sufT x) (qB - 1)
      simp only [KTMShift.delta_left, show qB - 1 + 1 = qB by omega] at hm
      exact hm.mono_band (by simp [qB]; omega) (by omega)
    obtain ⟨tSl, htSl, hSl⟩ := runs_slidePacketLeft_split (A := A) (base := base)
      (pref := pref0) (suf := sufT) (g := .tok .bindTok false) (x := x)
    have hSl' := hSl.mono_band (lo' := base) (hi' := hi) (by omega) (by omega)
    set T0 := splitTape A base pref0 (envEntryTokens q y b ++ suf) x
    have hT0eq : splitTape A base pref0 (.tok .bindTok false :: sufT) x = T0 := by
      simp [T0, sufT, hEntryEq]
    rw [hT0eq] at hSl'
    have hsr1 : (SymProg.scanR (symEq (.sym .qEnd))).Runs T0 q0 T0 (q0 + (x : ℤ) + 1)
        base hi (x + 2) :=
      (runs_scanR_qEnd_split (A := A) (base := base) (pref := pref0)
        (suf := envEntryTokens q y b ++ suf) (x := x)).mono_band
        (by simp) (by simp [qB] at hqB_hi ⊢; omega)
    have hmv1 : (SymProg.move .left).Runs T0 (q0 + (x : ℤ) + 1) T0 (q0 + (x : ℤ) + 2)
        base hi 1 := by
      have hm := SymProg.runs_move .left T0 (q0 + (x : ℤ) + 1)
      simp only [KTMShift.delta_left, show q0 + (x : ℤ) + 1 + 1 = q0 + (x : ℤ) + 2 by omega] at hm
      exact hm.mono_band (by simp [q0]; omega) (by simp [q0, qB] at hqB_hi ⊢; omega)
    have hT0_Q (k : ℕ) (hk : k < x + 2) :
        T0 (q0 + (k : ℤ)) = (packetList x)[k]'(by rw [packetList_length]; exact hk) := by
      dsimp only [T0]
      rw [show q0 + (k : ℤ) = base + ((pref0.length + k : ℕ) : ℤ) by simp [q0]; omega,
        splitTape_get (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega)]
      simp
    have hT0_B : T0 (q0 + (x : ℤ) + 2) = .tok .bindTok false := by
      dsimp only [T0]
      rw [show q0 + (x : ℤ) + 2 = base + ((pref0.length + (x + 2) : ℕ) : ℤ) by simp [q0]; omega,
        splitTape_get (by simp [hEntryEq]), List.getElem_append_right (by simp)]
      simp [packetList_eq, hEntryEq]
    have hT0_Y (k : ℕ) (hk : k < y) :
        T0 (q0 + (x : ℤ) + 3 + (k : ℤ)) = .tok .uOne false := by
      dsimp only [T0]
      rw [show q0 + (x : ℤ) + 3 + (k : ℤ) = base + ((pref0.length + (x + 2) + (k + 1) : ℕ) : ℤ) by
          simp [q0]; omega,
        splitTape_get (by simp [hEntryEq, hTailEq]; omega),
        List.getElem_append_right (by simp)]
      simp only [List.length_append, packetList_length, Nat.add_sub_cancel_left, hEntryEq,
        List.cons_append, List.getElem_cons_succ, hTailEq, List.append_assoc]
      rw [List.getElem_append_left (by simp [hk]), List.getElem_replicate]
    have hT0_V : T0 (q0 + (x : ℤ) + 3 + (y : ℤ)) = .tok .valTok false := by
      dsimp only [T0]
      rw [show q0 + (x : ℤ) + 3 + (y : ℤ) = base + ((pref0.length + (x + 2) + (y + 1) : ℕ) : ℤ) by
          simp [q0]; omega,
        splitTape_get (by simp [hEntryEq, hTailEq]; omega),
        List.getElem_append_right (by simp)]
      simp only [List.length_append, packetList_length, Nat.add_sub_cancel_left, hEntryEq,
        List.cons_append, List.getElem_cons_succ, hTailEq, List.append_assoc]
      rw [List.getElem_append_right (by rw [List.length_replicate])]
      simp
    have hsl1 : (SymProg.scanL (symEq (.sym .qStart))).Runs T0 (q0 + (x : ℤ) + 2) T0 q0
        base hi (x + 3) := by
      have hr := runs_scanL_qStart_from_suf0 (A := A) (base := base) (pref := pref0)
        (suf := tail ++ suf) (g := .tok .bindTok false) (x := x) (by simp)
      rw [show splitTape A base pref0 (.tok .bindTok false :: (tail ++ suf)) x = T0 by
        simp [T0, hEntryEq]] at hr
      exact hr.mono_band (by simp) (by simp [qB] at hqB_hi ⊢; omega)
    obtain ⟨tCmp, htCmp, hCmp⟩ := runs_cmpPacketWithBind hT0_Q hT0_B hT0_Y hT0_V
    have hhiCmp : q0 + (x : ℤ) + 3 + (y : ℤ) ≤ hi := by
      rw [hBodyLen] at hlen; simp [q0, hpref0_len]; omega
    have hCmp' := hCmp.mono_band (lo' := base) (hi' := hi) (by simp [q0]) hhiCmp
    set T1 := if x = y then Function.update T0 (q0 + (x : ℤ) + 3 + (y : ℤ)) (.sym .valHit) else T0
    have hT1_hit (hxy : x = y) :
        T1 = splitTape A base pref0 (envEntryHitTokens q y b ++ suf) x := by
      dsimp only [T1]; simp only [hxy, ↓reduceIte]
      have hlenH : (envEntryHitTokens q y b).length = (envEntryTokens q y b).length := by
        cases q <;> simp [envEntryHitTokens, envEntryTokens, rtQuantFrame_eq]
      have hHitAt (k : ℕ) (hk : k < (envEntryTokens q y b).length) :
          (envEntryHitTokens q y b)[k]'(by rw [hlenH]; exact hk) =
            if k = y + 1 then .sym .valHit else (envEntryTokens q y b)[k]'hk := by
        cases q with
        | true =>
          simp only [envEntryHitTokens, envEntryTokens, rtQuantFrame_eq, ↓reduceIte]
          cases k with
          | zero => simp
          | succ k' =>
            simp only [List.cons_append, List.nil_append, List.append_assoc, List.getElem_cons_succ,
              Nat.add_right_cancel_iff]
            by_cases h1 : k' < y
            · rw [List.getElem_append_left (by simp [h1]), List.getElem_append_left (by simp [h1])]
              simp [show k' ≠ y by omega]
            · rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_replicate]
              by_cases h2 : k' = y
              · subst h2; simp
              · obtain ⟨w, hw⟩ : ∃ w, k' - y = w + 1 := ⟨k' - y - 1, by omega⟩
                simp [h2, hw]
        | false =>
          simp only [envEntryHitTokens, envEntryTokens, Bool.false_eq_true, ↓reduceIte]
          cases k with
          | zero => simp
          | succ k' =>
            simp only [List.cons_append, List.nil_append, List.append_assoc, List.getElem_cons_succ,
              Nat.add_right_cancel_iff]
            by_cases h1 : k' < y
            · rw [List.getElem_append_left (by simp [h1]), List.getElem_append_left (by simp [h1])]
              simp [show k' ≠ y by omega]
            · rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_replicate]
              by_cases h2 : k' = y
              · subst h2; simp
              · obtain ⟨w, hw⟩ : ∃ w, k' - y = w + 1 := ⟨k' - y - 1, by omega⟩
                simp [h2, hw]
      have htotLen : (pref0 ++ packetList y ++ (envEntryHitTokens q y b ++ suf)).length =
          (pref0 ++ packetList y ++ (envEntryTokens q y b ++ suf)).length := by simp [hlenH]
      have hHitLen : y + 1 < (envEntryTokens q y b).length := by rw [hEntryEq]; simp; omega
      funext i; dsimp only [T0, splitTape_eq]; rw [hxy]
      by_cases h1 : i = q0 + (y : ℤ) + 3 + (y : ℤ)
      · subst h1; rw [Function.update_self,
          show q0 + (y : ℤ) + 3 + (y : ℤ) = base + ((pref0.length + (y + 2) + (y + 1) : ℕ) : ℤ) by
            simp [q0]; omega,
          tapePatch_apply_of_mem _ _ _ (by simp [hlenH]; omega),
          List.getElem_append_right (by simp),
          List.getElem_append_left (by simp [hlenH]; omega)]
        simpa [packetList_length] using (hHitAt (y + 1) hHitLen).symm
      · rw [Function.update_of_ne h1]
        by_cases hltB : i < base
        · rw [tapePatch_apply_of_lt _ _ _ hltB, tapePatch_apply_of_lt _ _ _ hltB]
        · by_cases hltE : i < base +
          ((pref0 ++ packetList y ++ (envEntryTokens q y b ++ suf)).length : ℤ)
          · set u := (i - base).toNat
            have hu : i = base + (u : ℤ) := by omega
            have huLt : u < (pref0 ++ packetList y ++ (envEntryTokens q y b ++ suf)).length := by
              omega
            rw [hu, tapePatch_apply_of_mem _ _ _ huLt,
              tapePatch_apply_of_mem _ _ _ (by rw [htotLen]; exact huLt)]
            by_cases huP : u < (pref0 ++ packetList y).length
            · rw [List.getElem_append_left huP, List.getElem_append_left huP]
            · have huGe : (pref0 ++ packetList y).length ≤ u := by omega
              rw [List.getElem_append_right huGe, List.getElem_append_right huGe]
              set v := u - (pref0 ++ packetList y).length
              have hvNe : v ≠ y + 1 := by
                intro hc; apply h1; simp only [v, List.length_append, packetList_length] at hc
                simp [q0]; omega
              by_cases hvE : v < (envEntryTokens q y b).length
              · rw [List.getElem_append_left hvE,
                List.getElem_append_left (by rw [hlenH]; exact hvE),
                  hHitAt v hvE]
                simp [hvNe]
              · rw [List.getElem_append_right (by omega),
                  List.getElem_append_right (by rw [hlenH]; omega)]
                simp [hlenH]
          · rw [tapePatch_apply_of_ge _ _ _ (by omega),
              tapePatch_apply_of_ge _ _ _ (by rw [htotLen]; omega)]
    have hT1_lt_v (i : ℤ) (hi1 : i < q0 + (x : ℤ) + 3 + (y : ℤ)) : T1 i = T0 i := by
      dsimp only [T1]; split_ifs
      · exact Function.update_of_ne (ne_of_lt hi1) _ _
      · rfl
    have hsr2 : (SymProg.scanR (symEq (.tok .bindTok false))).Runs T1 q0 T1 (q0 + (x : ℤ) + 2)
        base hi (x + 3) := by
      have hr := SymProg.runs_scanR (symEq (.tok .bindTok false)) T1 q0 (x + 2)
        (fun k hk => by
          rw [hT1_lt_v _ (by omega), hT0_Q k hk, packetList_getElem x k hk]
          split_ifs <;> simp)
        (by rw [show q0 + ((x + 2 : ℕ) : ℤ) = q0 + (x : ℤ) + 2 by omega,
              hT1_lt_v _ (by omega), hT0_B]; simp)
      rw [show q0 + ((x + 2 : ℕ) : ℤ) = q0 + (x : ℤ) + 2 by omega] at hr
      exact hr.mono_band (by simp [q0]) (by omega)
    have hmv2 : (SymProg.move .left).Runs T1 (q0 + (x : ℤ) + 2) T1 (q0 + (x : ℤ) + 3)
        base hi 1 := by
      have hm := SymProg.runs_move .left T1 (q0 + (x : ℤ) + 2)
      simp only [KTMShift.delta_left, show q0 + (x : ℤ) + 2 + 1 = q0 + (x : ℤ) + 3 by omega] at hm
      exact hm.mono_band (by simp [q0]; omega) (by omega)
    have hT1_V : T1 (q0 + (x : ℤ) + 3 + (y : ℤ)) =
        if x = y then .sym .valHit else .tok .valTok false := by
      dsimp only [T1]; split_ifs
      · exact Function.update_self _ _ _
      · exact hT0_V
    have hsr3 : (SymProg.scanR (fun g => !symEq (.tok .uOne false) g)).Runs T1 (q0 + (x : ℤ) + 3)
        T1 (q0 + (x : ℤ) + 3 + (y : ℤ)) base hi (y + 1) := by
      have hr := SymProg.runs_scanR (fun g => !symEq (.tok .uOne false) g) T1 (q0 + (x : ℤ) + 3) y
        (fun k hk => by rw [hT1_lt_v _ (by omega), hT0_Y k hk]; simp)
        (by rw [hT1_V]; split_ifs <;> simp)
      exact hr.mono_band (by simp [q0]; omega) (by omega)
    have hScanBack : (SymProg.scanL (symEq (.sym .qStart))).Runs T1 (q0 + (x : ℤ) + 3 + (y : ℤ))
        T1 q0 base hi (x + y + 4) := by
      have hr := SymProg.runs_scanL (symEq (.sym .qStart)) T1 (q0 + (x : ℤ) + 3 + (y : ℤ))
        (x + y + 3)
        (fun k hk => by
          cases k with
          | zero => simp only [Nat.cast_zero, sub_zero, hT1_V]; split_ifs <;> simp
          | succ k' =>
            by_cases h1 : k' < y
            · rw [show q0 + (x : ℤ) + 3 + (y : ℤ) - ((k' + 1 : ℕ) : ℤ) =
                    q0 + (x : ℤ) + 3 + ((y - 1 - k' : ℕ) : ℤ) by omega,
                hT1_lt_v _ (by omega), hT0_Y (y - 1 - k') (by omega)]; simp
            · by_cases h2 : k' = y
              · rw [show q0 + (x : ℤ) + 3 + (y : ℤ) - ((k' + 1 : ℕ) : ℤ) =
                q0 + (x : ℤ) + 2 by omega,
                  hT1_lt_v _ (by omega), hT0_B]; simp
              · set u := x + y + 2 - k'
                rw [show q0 + (x : ℤ) + 3 + (y : ℤ) - ((k' + 1 : ℕ) : ℤ) = q0 + (u : ℤ) by
                    simp [u]; omega,
                  hT1_lt_v _ (by simp [u]; omega), hT0_Q u (by simp [u]; omega),
                  packetList_getElem x u (by simp [u]; omega)]
                have huPos : u ≠ 0 := by simp [u]; omega
                by_cases huLe : u ≤ x <;> simp [huPos, huLe])
        (by rw [show q0 + (x : ℤ) + 3 + (y : ℤ) - ((x + y + 3 : ℕ) : ℤ) = q0 + ((0 : ℕ) : ℤ) by
              omega, hT1_lt_v _ (by omega), hT0_Q 0 (by omega)]; simp [packetList_eq])
      rw [show q0 + (x : ℤ) + 3 + (y : ℤ) - ((x + y + 3 : ℕ) : ℤ) = q0 by omega] at hr
      exact hr.mono_band (by simp [q0]) (by omega)
    by_cases hxy : x = y
    · -- Match! Halts loop on `.valHit`, then `scanL .qStart` returns to `q0`.
      have hIv := SymProg.runs_ite_true (symEq (.sym .valHit)) SymProg.nop
        (SymProg.scanL (symEq (.sym .qStart)))
        (by rw [hT1_V]; simp [hxy]) (SymProg.runs_nop T1 (q0 + (x : ℤ) + 3 + (y : ℤ)))
      have hIb := SymProg.runs_ite_true (symEq (.tok .bindTok false)) _
        (SymProg.scanL (symEq (.sym .qStart))) (by rw [hT0_B]; simp)
        (hsl1.seq (hCmp'.seq (hsr2.seq (hmv2.seq (hsr3.seq
          (hIv.mono_band (by omega) (by omega)))))))
      have hIe := SymProg.runs_ite_false (symEq (.sym .envWorkStart)) SymProg.nop _
        (by rw [hcellB]; simp)
        (hm2.seq (hSl'.seq (hsr1.seq (hmv1.seq (hIb.mono_band (by omega) (by omega))))))
      have hStep := hm1.seq (hIe.mono_band (by omega) (by omega))
      have hStop := (SymProg.runs_loop_stop (symEq (.sym .qStart)) slideLookupStep T1
        (q0 + (x : ℤ) + 3 + (y : ℤ))
        (by rw [hT1_V]; simp [hxy])).mono_band (lo' := base) (hi' := hi)
        (by simp [q0]; omega) hhiCmp
      have hLoopB := (SymProg.runs_loop_step (symEq (.sym .qStart)) slideLookupStep
        (by rw [hcellQB]; simp) hStep hStop).mono_band (lo' := base) (hi' := hi)
        (by simp [qB]; omega) (by simp [qB] at hqB_hi ⊢; omega)
      rw [show qB = base + (prefB.length : ℤ) by simp [qB, prefB]] at hLoopB
      obtain ⟨tSh, htSh, hSh⟩ := runs_slideShiftChain (A := A) (base := base) (hi := hi) (x := x)
        (L := L) hhi tail prefB suf hTailClean
        (by rw [hBodyLen] at hlen; simp [prefB, hpref0_len]; omega)
        (by simp [prefB]) hLoopB
      have hPost := (SymProg.runs_ite_false (symEq (.sym .envWorkStart)) (SymProg.move .left)
        (SymProg.scanL (symEq (.sym .qStart))) (by rw [hT1_V]; simp [hxy])
        hScanBack).mono_band (lo' := base) (hi' := hi) (by simp [q0]; omega) (by omega)
      have hT1_eq := hT1_hit hxy
      have hStartEq : splitTape A base (prefB ++ tail) suf x =
          splitTape A base ([.sym .envWorkStart] ++ entriesBody (es' ++ [(q, y, b)])) suf x := by
        simp [prefB, pref0, hBodyEq, hEntryEq, List.append_assoc]
      have hPosEq : base + ((prefB.length + tail.length : ℕ) : ℤ) =
          base + ((1 + (entriesBody (es' ++ [(q, y, b)])).length : ℕ) : ℤ) := by
        rw [hBodyLen]; simp [prefB, hpref0_len]; omega
      rw [hStartEq, hPosEq] at hSh
      have hPost' : (SymProg.ite (symEq (.sym .envWorkStart)) (SymProg.move .left)
            (SymProg.scanL (symEq (.sym .qStart)))).Runs
          T1 (q0 + (x : ℤ) + 3 + (y : ℤ))
          (splitTape A base pref0 (envEntryHitTokens q y b ++ suf) x)
          (base + (pref0.length : ℤ)) base hi (x + y + 4 + 1) := by
        rw [← hT1_eq]; exact hPost
      have hbd1 : tail.length * (4 * x + 24) + (y + 1) * (4 * x + 24) + 2 * y + 16 * x + 76 ≤
          (1 + tail.length) * (12 * x + 64) := by
        have h1 : (y + 1) * (4 * x + 24) ≤ tail.length * (4 * x + 24) :=
          Nat.mul_le_mul_right _ hy_le
        have h2 : (1 + tail.length) * (12 * x + 64) =
            tail.length * (4 * x + 24) + tail.length * (4 * x + 24) +
              tail.length * (4 * x + 16) + (12 * x + 64) := by ring
        have h3 : 4 * x + 2 * y + 12 ≤ tail.length * (4 * x + 16) := by
          have h3a : (4 * x + 16) * 1 ≤ (4 * x + 16) * tail.length :=
            Nat.mul_le_mul_left _ (by omega)
          have h3b : 2 * tail.length ≤ tail.length * (4 * x + 16) :=
            Nat.le_trans (by omega) (Nat.mul_le_mul_left tail.length (show 2 ≤ 4 * x + 16 by omega))
          have h3c : 4 * x + 12 + 2 * y ≤ 4 * x + 16 + 2 * (tail.length - 1) := by omega
          have h3d : (tail.length - 1) * (4 * x + 16) + (4 * x + 16) =
            tail.length * (4 * x + 16) := by
            cases htl : tail.length with
            | zero => omega
            | succ n => simp [Nat.add_mul]
          have h3e : 2 * (tail.length - 1) ≤ (tail.length - 1) * (4 * x + 16) :=
            Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (show 2 ≤ 4 * x + 16 by omega))
          omega
        omega
      have hbd2 : (1 + tail.length) * (12 * x + 64) ≤
          (entriesBody (es' ++ [(q, y, b)])).length * (12 * x + 64) := by
        rw [hBodyLen]; exact Nat.mul_le_mul_right _ (by omega)
      refine ⟨pref0, envEntryHitTokens q y b ++ suf, T1, q0 + (x : ℤ) + 3 + (y : ℤ), _, _, ?_,
        by simp [pref0], by omega, hSh, hPost'⟩
      rw [entriesMarkHit_snoc]; simp [pref0, hxy, List.append_assoc]
    · -- No match (`x ≠ y`): `T1 = T0`, `slideLookupStep` returns to `q0`, apply `ih`!
      have hT1_eq : T1 = T0 := by simp [T1, hxy]
      have hIv := SymProg.runs_ite_false (symEq (.sym .valHit)) SymProg.nop
        (SymProg.scanL (symEq (.sym .qStart))) (by rw [hT1_V]; simp [hxy]) hScanBack
      have hIb := SymProg.runs_ite_true (symEq (.tok .bindTok false)) _
        (SymProg.scanL (symEq (.sym .qStart))) (by rw [hT0_B]; simp)
        (hsl1.seq (hCmp'.seq (hsr2.seq (hmv2.seq (hsr3.seq
          (hIv.mono_band (by omega) (by omega)))))))
      have hIe := SymProg.runs_ite_false (symEq (.sym .envWorkStart)) SymProg.nop _
        (by rw [hcellB]; simp)
        (hm2.seq (hSl'.seq (hsr1.seq (hmv1.seq (hIb.mono_band (by omega) (by omega))))))
      have hStep := hm1.seq (hIe.mono_band (by omega) (by omega))
      rw [hT1_eq] at hStep
      obtain ⟨p₁, s₁, A1, h1, tLoop1, tPost1, hpEq, hpLen, htIH, hLoop1, hPost1⟩ :=
        ih (envEntryTokens q y b ++ suf) (by rw [hBodyEq] at hlen; simp at hlen ⊢; omega)
      rw [show base + ((1 + (entriesBody es').length : ℕ) : ℤ) =
        q0 by simp [q0, hpref0_len]] at hLoop1
      have hLoopB := (SymProg.runs_loop_step (symEq (.sym .qStart)) slideLookupStep
        (by rw [hcellQB]; simp) hStep hLoop1).mono_band (lo' := base) (hi' := hi)
        (by simp [qB]; omega) (by simp [qB] at hqB_hi ⊢; omega)
      rw [show qB = base + (prefB.length : ℤ) by simp [qB, prefB]] at hLoopB
      obtain ⟨tSh, htSh, hSh⟩ := runs_slideShiftChain (A := A) (base := base) (hi := hi) (x := x)
        (L := L) hhi tail prefB suf hTailClean
        (by rw [hBodyLen] at hlen; simp [prefB, hpref0_len]; omega)
        (by simp [prefB]) hLoopB
      have hStartEq : splitTape A base (prefB ++ tail) suf x =
          splitTape A base ([.sym .envWorkStart] ++ entriesBody (es' ++ [(q, y, b)])) suf x := by
        simp [prefB, pref0, hBodyEq, hEntryEq, List.append_assoc]
      have hPosEq : base + ((prefB.length + tail.length : ℕ) : ℤ) =
          base + ((1 + (entriesBody (es' ++ [(q, y, b)])).length : ℕ) : ℤ) := by
        rw [hBodyLen]; simp [prefB, hpref0_len]; omega
      rw [hStartEq, hPosEq] at hSh
      have hbd1 : tail.length * (4 * x + 24) + (y + 1) * (4 * x + 24) + 2 * y + 16 * x + 76 ≤
          (1 + tail.length) * (12 * x + 64) := by
        have h1 : (y + 1) * (4 * x + 24) ≤ tail.length * (4 * x + 24) :=
          Nat.mul_le_mul_right _ hy_le
        have h2 : (1 + tail.length) * (12 * x + 64) =
            tail.length * (4 * x + 24) + tail.length * (4 * x + 24) +
              tail.length * (4 * x + 16) + (12 * x + 64) := by ring
        have h3 : 4 * x + 2 * y + 12 ≤ tail.length * (4 * x + 16) := by
          have h3d : (tail.length - 1) * (4 * x + 16) + (4 * x + 16) =
            tail.length * (4 * x + 16) := by
            cases htl : tail.length with
            | zero => omega
            | succ n => simp [Nat.add_mul]
          have h3e : 2 * (tail.length - 1) ≤ (tail.length - 1) * (4 * x + 16) :=
            Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (show 2 ≤ 4 * x + 16 by omega))
          omega
        omega
      have hbdTot : (entriesBody (es' ++ [(q, y, b)])).length * (12 * x + 64) =
          (entriesBody es').length * (12 * x + 64) + (1 + tail.length) * (12 * x + 64) := by
        rw [hBodyLen]; ring
      refine ⟨p₁, s₁, A1, h1, _, _, ?_, hpLen, by omega, hSh, hPost1⟩
      rw [entriesMarkHit_snoc]; simp [Ne.symm hxy, hpEq, List.append_assoc]

/-- Return phase of `slideLookup`: slides the packet rightward across all of `s₁` until hitting
blank immediately right of `.qEnd` at `base + L + x + 2`. -/
private theorem runs_slideReturnPhase {A : ℤ → MCAlpha} {base hi : ℤ} {x L : ℕ}
    (hhi : base + ((L + x + 2 : ℕ) : ℤ) ≤ hi)
    (hblEnd : A (base + ((L + x + 2 : ℕ) : ℤ)) = MCAlpha.blank)
    (s₁ p₁ : List MCAlpha)
    (hlen : p₁.length + s₁.length = L)
    (hs₁ : ∀ g ∈ s₁, g ≠ MCAlpha.blank ∧ g ≠ .sym .qStart) :
    ∃ t ≤ s₁.length * (4 * x + 20) + x + 6,
      (SymProg.loop (symEq (.sym .qStart)) slideReturnStep).Runs
        (splitTape A base p₁ s₁ x) (base + (p₁.length : ℤ))
        (splitTape A base (p₁ ++ s₁) [] x) (base + ((L + x + 2 : ℕ) : ℤ)) base hi t := by
  induction s₁ generalizing p₁ with
  | nil =>
    simp only [List.length_nil, add_zero, zero_mul, zero_add, List.append_nil] at hlen ⊢
    set qPos := base + (p₁.length : ℤ)
    have hcellQ : splitTape A base p₁ [] x qPos = .sym .qStart := by
      rw [show qPos = base + ((p₁.length + 0 : ℕ) : ℤ) by simp [qPos],
        splitTape_get (by simp), List.getElem_append_left (by simp),
        List.getElem_append_right (by omega)]
      simp [packetList_eq]
    have h1 : (SymProg.scanR (symEq (.sym .qEnd))).Runs (splitTape A base p₁ [] x) qPos
        (splitTape A base p₁ [] x) (qPos + (x : ℤ) + 1) base hi (x + 2) :=
      (runs_scanR_qEnd_split (A := A) (base := base) (pref := p₁) (suf := []) (x := x)).mono_band
        (by simp) (by omega)
    have h2 : (SymProg.move .left).Runs (splitTape A base p₁ [] x) (qPos + (x : ℤ) + 1)
        (splitTape A base p₁ [] x) (base + ((L + x + 2 : ℕ) : ℤ)) base hi 1 := by
      have hm := SymProg.runs_move .left (splitTape A base p₁ [] x) (qPos + (x : ℤ) + 1)
      simp only [KTMShift.delta_left,
        show qPos + (x : ℤ) + 1 + 1 =
          base + ((L + x + 2 : ℕ) : ℤ) by simp [qPos, hlen]; omega] at hm
      exact hm.mono_band (by simp [qPos]; omega) (by omega)
    have hcellBl : splitTape A base p₁ [] x (base + ((L + x + 2 : ℕ) : ℤ)) = MCAlpha.blank := by
      dsimp only [splitTape_eq]
      rw [tapePatch_apply_of_ge _ _ _ (by simp [hlen]; omega), hblEnd]
    have hI := SymProg.runs_ite_true (symEq MCAlpha.blank) SymProg.nop
      ((SymProg.scanL (symEq (.sym .qStart))).seq slidePacketRight)
      (A := splitTape A base p₁ [] x) (h := base + ((L + x + 2 : ℕ) : ℤ))
      (by rw [hcellBl]; simp) (SymProg.runs_nop _ _)
    have hStep := h1.seq (h2.seq (hI.mono_band (by omega) (by omega)))
    have hStop := (SymProg.runs_loop_stop (symEq (.sym .qStart)) slideReturnStep
      (splitTape A base p₁ [] x) (base + ((L + x + 2 : ℕ) : ℤ))
      (by rw [hcellBl]; simp)).mono_band (lo' := base) (hi' := hi) (by omega) (by omega)
    have hComb := SymProg.runs_loop_step (symEq (.sym .qStart)) slideReturnStep
      (by rw [hcellQ]; simp) hStep hStop
    exact ⟨_, by omega, hComb.mono_band (by omega) (by omega)⟩
  | cons g s' ih =>
    have hgNbl : g ≠ MCAlpha.blank := (hs₁ g (by simp)).1
    have hgNq : g ≠ .sym .qStart := (hs₁ g (by simp)).2
    set qPos := base + (p₁.length : ℤ)
    have hqHi : qPos + (x : ℤ) + 2 ≤ hi := by
      simp only [List.length_cons] at hlen; simp [qPos]; omega
    have hcellQ : splitTape A base p₁ (g :: s') x qPos = .sym .qStart := by
      rw [show qPos = base + ((p₁.length + 0 : ℕ) : ℤ) by simp [qPos],
        splitTape_get (by simp), List.getElem_append_left (by simp),
        List.getElem_append_right (by omega)]
      simp [packetList_eq]
    have h1 : (SymProg.scanR (symEq (.sym .qEnd))).Runs (splitTape A base p₁ (g :: s') x) qPos
        (splitTape A base p₁ (g :: s') x) (qPos + (x : ℤ) + 1) base hi (x + 2) :=
      (runs_scanR_qEnd_split (A := A) (base := base) (pref := p₁) (suf := g :: s') (x :=
        x)).mono_band
        (by simp) (by omega)
    have h2 : (SymProg.move .left).Runs (splitTape A base p₁ (g :: s') x) (qPos + (x : ℤ) + 1)
        (splitTape A base p₁ (g :: s') x) (qPos + (x : ℤ) + 2) base hi 1 := by
      have hm := SymProg.runs_move .left (splitTape A base p₁ (g :: s') x) (qPos + (x : ℤ) + 1)
      simp only [KTMShift.delta_left, show qPos + (x : ℤ) + 1 + 1 =
        qPos + (x : ℤ) + 2 by omega] at hm
      exact hm.mono_band (by simp [qPos]; omega) (by omega)
    have hcellG : splitTape A base p₁ (g :: s') x (qPos + (x : ℤ) + 2) = g := by
      rw [show qPos + (x : ℤ) + 2 = base + ((p₁.length + (x + 2) : ℕ) : ℤ) by simp [qPos]; omega,
        splitTape_get (by simp), List.getElem_append_right (by simp)]
      simp [packetList_eq]
    have h3 : (SymProg.scanL (symEq (.sym .qStart))).Runs (splitTape A base p₁ (g :: s') x)
        (qPos + (x : ℤ) + 2) (splitTape A base p₁ (g :: s') x) qPos base hi (x + 3) :=
      (runs_scanL_qStart_from_suf0 (A := A) (base := base) (pref := p₁) (suf := s') (g := g)
        (x := x) hgNq).mono_band (by simp) (by omega)
    obtain ⟨tSr, htSr, hSr⟩ := runs_slidePacketRight_split (A := A) (base := base) (pref := p₁)
      (suf := s') (g := g) (x := x)
    have hSr' := hSr.mono_band (lo' := base) (hi' := hi) (by simp) (by omega)
    have hI := SymProg.runs_ite_false (symEq MCAlpha.blank) SymProg.nop _
      (by rw [hcellG]; exact symEq_of_ne hgNbl) (h3.seq hSr')
    have hStep := h1.seq (h2.seq (hI.mono_band (by omega) (by omega)))
    obtain ⟨tRest, htRest, hRest⟩ := ih (p₁ ++ [g]) (by simp at hlen ⊢; omega)
      (fun z hz => hs₁ z (by simp [hz]))
    simp only [List.length_append, List.length_cons, List.length_nil] at hRest
    have hComb := (SymProg.runs_loop_step (symEq (.sym .qStart)) slideReturnStep
      (by rw [hcellQ]; simp) hStep hRest).mono_band (lo' := base) (hi' := hi) (by omega) (by omega)
    have hmul : (s'.length + 1) * (4 * x + 20) = s'.length * (4 * x + 20) + (4 * x + 20) := by ring
    refine ⟨_, ?_, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hComb⟩
    simp only [List.length_cons]; omega

/-! ### Part 4: Full Verification of `slideLookupOver` and `slideLookup` -/

/-- Verification of `slideLookupOver stopSym` over any entry sequence `es` followed by an optional
clean trailer `tr` whose `[.envEnd] ++ tr` ends with `.sym stopSym`. -/
theorem runs_slideLookupOver_entries {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m x : ℕ}
    (stopSym : MCSym) (es : List (Bool × ℕ × Fin m)) (tr : List MCAlpha)
    (hstopQ : stopSym ≠ .qStart ∧ stopSym ≠ .qEnd)
    (htrClean : ∀ g ∈ tr, g ≠ .tok .bindTok false ∧ g ≠ .sym .envWorkStart ∧
      g ≠ .sym .qStart ∧ g ≠ MCAlpha.blank)
    (htrEnd : ([MCAlpha.sym .envEnd] ++ tr)[tr.length]'(by simp) = .sym stopSym)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank) :
    let body := entriesBody es
    let bodyHit := entriesMarkHit es x
    let stopPos := hdrEndPos + 2 + (body.length : ℤ) + (tr.length : ℤ)
    let hi := stopPos + (x : ℤ) + 3
    let L := body.length + 2 + tr.length
    ∃ t ≤ L * (16 * x + 84) + 8 * x + 50,
      (slideLookupOver stopSym).Runs
        (tapePatch A (hdrEndPos + 1)
          ([.sym .envWorkStart] ++ body ++ [.sym .envEnd] ++ tr ++ packetList x))
        (stopPos + 1)
        (tapePatch A (hdrEndPos + 1) ([.sym .envWorkStart] ++ bodyHit ++ [.sym .envEnd] ++ tr))
        stopPos (hdrEndPos + 1) hi t := by
  dsimp only
  set base := hdrEndPos + 1
  set body := entriesBody es
  set bodyHit := entriesMarkHit es x
  set suf0 := [MCAlpha.sym .envEnd] ++ tr
  set stopPos := hdrEndPos + 2 + (body.length : ℤ) + (tr.length : ℤ)
  set hi := stopPos + (x : ℤ) + 3
  set L := body.length + 2 + tr.length
  have hhiEq : base + ((L + x + 2 : ℕ) : ℤ) = hi := by simp [base, L, hi, stopPos]; omega
  -- Step 1 & 2: Search phase over `es` with `suf := suf0`, prefixed by `slideShiftChain` over
  -- `suf0`.
  obtain ⟨p₁, s₁, A1, h1, tLoop1, tPost1, hpEq, hpLen, htS, hLoop1, hPost1⟩ :=
    runs_slideSearchPhase (A := A) (base := base) (hi := hi) (x := x) (L := L)
      (by omega) es suf0 (by simp [L, body, suf0]; omega)
  have hsuf0Clean : ∀ g ∈ suf0, g ≠ .tok .bindTok false ∧ g ≠ .sym .envWorkStart ∧
      g ≠ .sym .qStart := by
    intro g hg; simp only [suf0, List.cons_append, List.nil_append, List.mem_cons] at hg
    rcases hg with rfl | h
    · simp
    · exact ⟨(htrClean g h).1, (htrClean g h).2.1, (htrClean g h).2.2.1⟩
  obtain ⟨tSh, htSh, hSh⟩ := runs_slideShiftChain (A := A) (base := base) (hi := hi) (x := x)
    (L := L) (by omega) suf0 ([.sym .envWorkStart] ++ body) [] hsuf0Clean
    (by simp [L, body, suf0]; omega) (by simp)
    (by simpa [List.append_nil, List.length_append, Nat.add_comm] using hLoop1)
  have hSh_start : splitTape A base (([.sym .envWorkStart] ++ body) ++ suf0) [] x =
      tapePatch A base ([.sym .envWorkStart] ++ body ++ [.sym .envEnd] ++ tr ++ packetList x) := by
    simp [splitTape_eq, suf0, List.append_assoc]
  have hSh_pos : base + ((([MCAlpha.sym .envWorkStart] ++ body).length + suf0.length : ℕ) : ℤ) =
      stopPos + 1 := by simp [base, suf0, stopPos]; omega
  rw [hSh_start, hSh_pos] at hSh
  -- Step 3: Return phase.
  have hlenTot : p₁.length + s₁.length = L := by
    have hl := congrArg List.length hpEq
    simp only [List.length_append, List.length_cons, List.length_nil, entriesMarkHit_length] at hl
    simp [L, body, suf0] at hl ⊢; omega
  have hs₁_clean : ∀ g ∈ s₁, g ≠ MCAlpha.blank ∧ g ≠ .sym .qStart := by
    intro g hg
    have hmem : g ∈ [.sym .envWorkStart] ++ entriesMarkHit es x ++ suf0 := by
      rw [← hpEq]; exact List.mem_append_right p₁ hg
    simp only [suf0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (rfl | hm) | (rfl | htr)
    · simp
    · rcases entriesMarkHit_mem hm with h | h | h | h | h <;> (rw [h]; simp)
    · simp
    · exact ⟨(htrClean g htr).2.2.2, (htrClean g htr).2.2.1⟩
  obtain ⟨tR, htR, hR⟩ := runs_slideReturnPhase (A := A) (base := base) (hi := hi) (x := x) (L := L)
    (by omega) (hbl _ (by simp [base]; omega)) s₁ p₁ hlenTot hs₁_clean
  rw [hpEq, hhiEq] at hR
  -- Step 4: `move .right` then `symEraseL stopSym`.
  set Tpre := splitTape A base ([.sym .envWorkStart] ++ bodyHit ++ suf0) [] x
  have hmv : (SymProg.move .right).Runs Tpre hi Tpre (hi - 1) base hi 1 := by
    have hm := SymProg.runs_move .right Tpre hi
    simp only [KTMShift.delta_right, show hi + -1 = hi - 1 by omega] at hm
    exact hm.mono_band (by simp [base, hi, stopPos]; omega) (by omega)
  have hTpre_len : ([MCAlpha.sym .envWorkStart] ++ bodyHit ++ suf0).length = L := by
    simp [L, bodyHit, body, suf0, entriesMarkHit_length]; omega
  have hidxLt : 1 + bodyHit.length + tr.length < L := by
    simp [L, bodyHit, body, entriesMarkHit_length]; omega
  have hdEr : hi - 1 - ((x + 2 : ℕ) : ℤ) = stopPos := by simp [hi, stopPos]; omega
  have hEr := runs_symEraseL (symEq (.sym stopSym)) Tpre (hi - 1) (x + 2)
    (fun q hq => by
      set u := x + 1 - q
      dsimp only [Tpre]
      rw [show hi - 1 - (q : ℤ) = base + ((L + u : ℕ) : ℤ) by simp [hi, base, L, stopPos, u]; omega,
        splitTape_get (by rw [List.length_append, List.length_append, hTpre_len, packetList_length]
                          simp [u]; omega),
        List.getElem_append_left (by rw [List.length_append, hTpre_len, packetList_length]; omega),
        List.getElem_append_right (by rw [hTpre_len]; omega)]
      simp only [hTpre_len, Nat.add_sub_cancel_left]
      rw [packetList_getElem x u (by simp [u]; omega)]
      split_ifs <;> simp [hstopQ.1.symm, hstopQ.2.symm])
    (by dsimp only [Tpre]
        rw [hdEr, show stopPos = base + ((1 + bodyHit.length + tr.length : ℕ) : ℤ) by
              simp [base, stopPos, bodyHit, body, entriesMarkHit_length]; omega,
          splitTape_get
            (by rw [List.length_append, List.length_append, hTpre_len, packetList_length]
                simp; omega),
          List.getElem_append_left
            (by rw [List.length_append, hTpre_len, packetList_length]; omega),
          List.getElem_append_left (by rw [hTpre_len]; exact hidxLt),
          List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil]
        have hidx : 1 + bodyHit.length + tr.length - (1 + bodyHit.length) = tr.length := by omega
        simp only [hidx, suf0, htrEnd]; simp)
  rw [hdEr] at hEr
  have hErEq : tapePatch Tpre (stopPos + 1) (List.replicate (x + 2) MCAlpha.blank) =
      tapePatch A base ([.sym .envWorkStart] ++ bodyHit ++ [.sym .envEnd] ++ tr) := by
    have hAssoc : [MCAlpha.sym .envWorkStart] ++ bodyHit ++ suf0 =
        [.sym .envWorkStart] ++ bodyHit ++ [.sym .envEnd] ++ tr := by simp [suf0, List.append_assoc]
    funext i
    by_cases h1 : i < stopPos + 1
    · rw [tapePatch_apply_of_lt _ _ _ h1]
      by_cases h0' : i < base
      · dsimp only [Tpre, splitTape_eq]
        rw [tapePatch_apply_of_lt _ _ _ h0', tapePatch_apply_of_lt _ _ _ h0']
      · set u := (i - base).toNat
        have hu : u < L := by simp [u, base, stopPos, L] at h1 ⊢; omega
        dsimp only [Tpre, splitTape_eq]
        rw [show i = base + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _
            (by rw [List.length_append, List.length_append, hTpre_len]; simp; omega),
          tapePatch_apply_of_mem _ _ _ (by rw [← hAssoc, hTpre_len]; exact hu),
          List.getElem_append_left
            (by rw [List.length_append, hTpre_len, packetList_length]; omega),
          List.getElem_append_left (by rw [hTpre_len]; exact hu)]
        simp only [hAssoc]
    · by_cases h2 : i < stopPos + 1 + ((x + 2 : ℕ) : ℤ)
      · set u := (i - (stopPos + 1)).toNat
        rw [show i = stopPos + 1 + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega), List.getElem_replicate,
          tapePatch_apply_of_ge _ _ _ (by rw [← hAssoc, hTpre_len]; simp [base, stopPos, L]; omega),
          hbl _ (by simp [stopPos]; omega)]
      · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega)]
        dsimp only [Tpre, splitTape_eq]
        rw [tapePatch_apply_of_ge _ _ _
            (by rw [List.length_append, List.length_append, hTpre_len, packetList_length]
                simp only [List.length_nil, add_zero, base, stopPos, L] at h2 ⊢; omega),
          tapePatch_apply_of_ge _ _ _
            (by rw [← hAssoc, hTpre_len]; simp only [base, stopPos, L] at h2 ⊢; omega)]
  rw [hErEq] at hEr
  have hEr' := hEr.mono_band (lo' := base) (hi' := hi)
    (by simp [base, stopPos]; omega) (by omega)
  have htot := hSh.seq (hPost1.seq (hR.seq (hmv.seq hEr')))
  have hbody_le : body.length + suf0.length ≤ L := by simp [L, suf0]; omega
  have hs1_le : s₁.length ≤ L := by omega
  have hm1 : suf0.length * (4 * x + 24) + body.length * (12 * x + 64) ≤ L * (12 * x + 64) := by
    have h1 : suf0.length * (4 * x + 24) ≤ suf0.length * (12 * x + 64) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (body.length + suf0.length) * (12 * x + 64) =
        body.length * (12 * x + 64) + suf0.length * (12 * x + 64) := by ring
    have h3 : (body.length + suf0.length) * (12 * x + 64) ≤ L * (12 * x + 64) :=
      Nat.mul_le_mul_right _ hbody_le
    omega
  have hm2 : s₁.length * (4 * x + 20) ≤ L * (4 * x + 20) := Nat.mul_le_mul_right _ hs1_le
  have hmul : L * (16 * x + 84) = L * (12 * x + 64) + L * (4 * x + 20) := by ring
  exact ⟨_, by dsimp only [body] at *; omega, htot⟩

/-- Generalized `slideLookupOver` verification on `rtEnvTape A hdrEndPos s₀ qs` followed by a clean
trailer `tr` (preserving `tr` and halting at `stopPos := envEnd + tr.length`). -/
theorem runs_slideLookupOver {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m x : ℕ}
    (stopSym : MCSym) {s₀ qs : List (ℕ × Fin m)} (tr : List MCAlpha)
    (hstopQ : stopSym ≠ .qStart ∧ stopSym ≠ .qEnd)
    (htrClean : ∀ g ∈ tr, g ≠ .tok .bindTok false ∧ g ≠ .sym .envWorkStart ∧
      g ≠ .sym .qStart ∧ g ≠ MCAlpha.blank)
    (htrEnd : ([MCAlpha.sym .envEnd] ++ tr)[tr.length]'(by simp) = .sym stopSym)
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let stopPos := envEnd + (tr.length : ℤ)
    let hi := stopPos + (x : ℤ) + 3
    let L := (rtEnvBody s₀ qs).length + 2 + tr.length
    ∃ t ≤ L * (16 * x + 84) + 8 * x + 50,
      (slideLookupOver stopSym).Runs
        (tapePatch (tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) tr) (stopPos + 1)
          (packetList x))
        (stopPos + 1)
        (tapePatch (rtEnvHitTape A hdrEndPos s₀ qs x) (envEnd + 1) tr)
        stopPos (hdrEndPos + 1) hi t := by
  dsimp only
  have hEqBody := rtEnvBody_eq_entriesBody s₀ qs
  have hStart : tapePatch (tapePatch (rtEnvTape A hdrEndPos s₀ qs)
        (hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + 1) tr)
        (hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + (tr.length : ℤ) + 1) (packetList x) =
      tapePatch A (hdrEndPos + 1)
        ([.sym .envWorkStart] ++ entriesBody (rtEnvEntries s₀ qs) ++ [.sym .envEnd] ++ tr ++
          packetList x) := by
    dsimp only [rtEnvTape_eq, rtEnvList_eq]
    have hlen1 : ([MCAlpha.sym .envWorkStart] ++ rtEnvBody s₀ qs ++ [MCAlpha.sym .envEnd]).length =
        (rtEnvBody s₀ qs).length + 2 := by simp
    rw [show hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + 1 =
          hdrEndPos + 1 +
            (([MCAlpha.sym .envWorkStart] ++ rtEnvBody s₀ qs ++ [MCAlpha.sym .envEnd]).length : ℤ)
          by rw [hlen1]; omega, ← tapePatch_append]
    rw [show hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + (tr.length : ℤ) + 1 =
          hdrEndPos + 1 +
            ((([MCAlpha.sym .envWorkStart] ++ rtEnvBody s₀ qs ++ [MCAlpha.sym .envEnd]) ++
              tr).length : ℤ) by simp; omega, ← tapePatch_append, hEqBody]
  have hFin : tapePatch (rtEnvHitTape A hdrEndPos s₀ qs x)
        (hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + 1) tr =
      tapePatch A (hdrEndPos + 1)
        ([.sym .envWorkStart] ++ entriesMarkHit (rtEnvEntries s₀ qs) x ++ [.sym .envEnd] ++ tr)
          := by
    dsimp only [rtEnvHitTape]
    have hlen1 : ([MCAlpha.sym .envWorkStart] ++ entriesMarkHit (rtEnvEntries s₀ qs) x ++
        [MCAlpha.sym .envEnd]).length = (rtEnvBody s₀ qs).length + 2 := by
      simp [entriesMarkHit_length, ← hEqBody]
    rw [show hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ) + 1 =
          hdrEndPos + 1 + (([MCAlpha.sym .envWorkStart] ++ entriesMarkHit (rtEnvEntries s₀ qs) x ++
            [MCAlpha.sym .envEnd]).length : ℤ) by rw [hlen1]; omega, ← tapePatch_append]
  rw [hStart, hFin]
  simpa only [hEqBody] using runs_slideLookupOver_entries (A := A) (hdrEndPos := hdrEndPos)
    (x := x) stopSym (rtEnvEntries s₀ qs) tr hstopQ htrClean htrEnd hbl

/-- Specialized `slideLookup` verification on `rtEnvTape A hdrEndPos s₀ qs` (empty trailer). -/
theorem runs_slideLookup {A : ℤ → MCAlpha} {hdrEndPos : ℤ} {m x : ℕ}
    {s₀ qs : List (ℕ × Fin m)}
    (hbl : ∀ i : ℤ, hdrEndPos < i → A i = MCAlpha.blank) :
    let envEnd := hdrEndPos + 2 + ((rtEnvBody s₀ qs).length : ℤ)
    let hi := envEnd + (x : ℤ) + 3
    let L := (rtEnvBody s₀ qs).length + 2
    ∃ t ≤ L * (16 * x + 84) + 8 * x + 50,
      slideLookup.Runs
        (tapePatch (rtEnvTape A hdrEndPos s₀ qs) (envEnd + 1) (packetList x))
        (envEnd + 1)
        (rtEnvHitTape A hdrEndPos s₀ qs x) envEnd (hdrEndPos + 1) hi t := by
  dsimp only
  have htp0 (B : ℤ → MCAlpha) (p : ℤ) : tapePatch B p [] = B := by
    funext i; by_cases h : i < p
    · exact tapePatch_apply_of_lt B p [] h
    · exact tapePatch_apply_of_ge B p [] (by simp; omega)
  simpa [slideLookup, htp0] using runs_slideLookupOver (A := A) (hdrEndPos := hdrEndPos)
    (x := x) .envEnd (s₀ := s₀) (qs := qs) [] (by simp) (by simp) (by simp) hbl

end Papers.arxiv_2502_12939

