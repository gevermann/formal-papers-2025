module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Caires, "Thread and Memory-Safe
   Programming with CLASS", arXiv:2505.20848, https://arxiv.org/abs/2505.20848, DOI:
   https://doi.org/10.4204/EPTCS.420.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20848.CoreTyping

/-!
# Evaluation Contexts and Channel-Focused Extraction for Core CLASS

This module defines linear evaluation contexts (`CtxFrame`, `LinearCtx`), same-channel
cell-sharing trees (`PureShareCtx`), their typing judgments (`FrameTyping`, `LinearCtxTyping`,
`PureShareCtxTyping`), and channel-focused context extraction (`ExtractLinear`, `ExtractShare`).

## Main definitions

- `Papers.arxiv_2505_20848.CtxFrame`, `Papers.arxiv_2505_20848.LinearCtx`:
  Single-frame and multi-frame linear evaluation contexts.
- `Papers.arxiv_2505_20848.PureShareCtx`: Same-channel cell-sharing tree.
- `Papers.arxiv_2505_20848.ExtractLinear`, `Papers.arxiv_2505_20848.ExtractShare`:
  Channel-focused extraction relations splitting ambient frames from cell-sharing trees.

## Main results

- `Papers.arxiv_2505_20848.LinearCtxTyping.plug`: Plugging a retyped process into a linear
  context preserves CLASS typing.
- `Papers.arxiv_2505_20848.PureShareCtxTyping.plug`: Plugging a locked or unlocked cell
  process into a `PureShareCtx` preserves CLASS typing across mode switches.
- `Papers.arxiv_2505_20848.ExtractLinear.typing_split`,
  `Papers.arxiv_2505_20848.ExtractShare.typing_split`: Typing decomposition for extracted
  processes.
-/

public section

namespace Papers.arxiv_2505_20848

/-! ### Linear and Cell-Sharing Evaluation Contexts -/

/-- A single evaluation-context frame surrounding an active sub-process. -/
inductive CtxFrame : Type where
  /-- Hole in left branch of `par`. -/
  | parL (r : Process)
  /-- Hole in right branch of `par`. -/
  | parR (l : Process)
  /-- Hole in left branch of `cut y a`. -/
  | cutL (y : Chan) (a : SessTy) (r : Process)
  /-- Hole in right branch of `cut y a`. -/
  | cutR (y : Chan) (a : SessTy) (l : Process)
  /-- Hole in left branch of `share mode c` (for an ambient cell channel `c`). -/
  | shareL (mode : ShareMode) (c : Chan) (r : Process)
  /-- Hole in right branch of `share mode c` (for an ambient cell channel `c`). -/
  | shareR (mode : ShareMode) (c : Chan) (l : Process)
  /-- Hole in left branch of `shareExp c`. -/
  | shareExpL (c : Chan) (r : Process)
  /-- Hole in right branch of `shareExp c`. -/
  | shareExpR (c : Chan) (l : Process)
deriving Repr

/-- Plug a process into a single `CtxFrame`. -/
@[expose] def CtxFrame.fill : CtxFrame → Process → Process
  | .parL r, p => .par p r
  | .parR l, q => .par l q
  | .cutL y a r, p => .cut y a p r
  | .cutR y a l, q => .cut y a l q
  | .shareL m c r, p => .share m c p r
  | .shareR m c l, q => .share m c l q
  | .shareExpL c r, p => .shareExp c p r
  | .shareExpR c l, q => .shareExp c l q

/-- Apply a channel permutation to a single `CtxFrame`. -/
@[expose] def CtxFrame.perm (σ : Equiv.Perm Chan) : CtxFrame → CtxFrame
  | .parL r => .parL (r.perm σ)
  | .parR l => .parR (l.perm σ)
  | .cutL y a r => .cutL (σ y) a (r.perm σ)
  | .cutR y a l => .cutR (σ y) a (l.perm σ)
  | .shareL m c r => .shareL m (σ c) (r.perm σ)
  | .shareR m c l => .shareR m (σ c) (l.perm σ)
  | .shareExpL c r => .shareExpL (σ c) (r.perm σ)
  | .shareExpR c l => .shareExpR (σ c) (l.perm σ)

@[simp] theorem CtxFrame.fill_parL (r p : Process) : (CtxFrame.parL r).fill p = .par p r := rfl
@[simp] theorem CtxFrame.fill_parR (l q : Process) : (CtxFrame.parR l).fill q = .par l q := rfl
@[simp] theorem CtxFrame.fill_cutL (y : Chan) (a : SessTy) (r p : Process) :
    (CtxFrame.cutL y a r).fill p = .cut y a p r := rfl
@[simp] theorem CtxFrame.fill_cutR (y : Chan) (a : SessTy) (l q : Process) :
    (CtxFrame.cutR y a l).fill q = .cut y a l q := rfl
@[simp] theorem CtxFrame.fill_shareL (m : ShareMode) (c : Chan) (r p : Process) :
    (CtxFrame.shareL m c r).fill p = .share m c p r := rfl
@[simp] theorem CtxFrame.fill_shareR (m : ShareMode) (c : Chan) (l q : Process) :
    (CtxFrame.shareR m c l).fill q = .share m c l q := rfl
@[simp] theorem CtxFrame.fill_shareExpL (c : Chan) (r p : Process) :
    (CtxFrame.shareExpL c r).fill p = .shareExp c p r := rfl
@[simp] theorem CtxFrame.fill_shareExpR (c : Chan) (l q : Process) :
    (CtxFrame.shareExpR c l).fill q = .shareExp c l q := rfl

@[simp] theorem CtxFrame.perm_parL (σ : Equiv.Perm Chan) (r : Process) :
    (CtxFrame.parL r).perm σ = .parL (r.perm σ) := rfl
@[simp] theorem CtxFrame.perm_parR (σ : Equiv.Perm Chan) (l : Process) :
    (CtxFrame.parR l).perm σ = .parR (l.perm σ) := rfl
@[simp] theorem CtxFrame.perm_cutL (σ : Equiv.Perm Chan) (y : Chan) (a : SessTy) (r : Process) :
    (CtxFrame.cutL y a r).perm σ = .cutL (σ y) a (r.perm σ) := rfl
@[simp] theorem CtxFrame.perm_cutR (σ : Equiv.Perm Chan) (y : Chan) (a : SessTy) (l : Process) :
    (CtxFrame.cutR y a l).perm σ = .cutR (σ y) a (l.perm σ) := rfl
@[simp] theorem CtxFrame.perm_shareL (σ : Equiv.Perm Chan) (m : ShareMode) (c : Chan)
    (r : Process) : (CtxFrame.shareL m c r).perm σ = .shareL m (σ c) (r.perm σ) := rfl
@[simp] theorem CtxFrame.perm_shareR (σ : Equiv.Perm Chan) (m : ShareMode) (c : Chan)
    (l : Process) : (CtxFrame.shareR m c l).perm σ = .shareR m (σ c) (l.perm σ) := rfl
@[simp] theorem CtxFrame.perm_shareExpL (σ : Equiv.Perm Chan) (c : Chan) (r : Process) :
    (CtxFrame.shareExpL c r).perm σ = .shareExpL (σ c) (r.perm σ) := rfl
@[simp] theorem CtxFrame.perm_shareExpR (σ : Equiv.Perm Chan) (c : Chan) (l : Process) :
    (CtxFrame.shareExpR c l).perm σ = .shareExpR (σ c) (l.perm σ) := rfl

/-- Weight contributed by a single `CtxFrame`. -/
@[expose] def CtxFrame.weight : CtxFrame → ℕ
  | .parL r | .parR r => r.weight
  | .cutL _ _ r | .cutR _ _ r => 1 + r.weight
  | .shareL _ _ r | .shareR _ _ r => 3 + r.weight
  | .shareExpL _ r | .shareExpR _ r => 3 + r.weight

/-- Exponential usage count contributed by a single `CtxFrame`. -/
@[expose] def CtxFrame.expUses : CtxFrame → ℕ
  | .parL r | .parR r | .cutL _ _ r | .cutR _ _ r
  | .shareL _ _ r | .shareR _ _ r => r.expUses
  | .shareExpL _ r | .shareExpR _ r => 1 + r.expUses

/-- `FirstOrderExp` predicate on a single `CtxFrame`. -/
@[expose] def CtxFrame.FirstOrderExp : CtxFrame → Prop
  | .parL r | .parR r | .cutL _ _ r | .cutR _ _ r
  | .shareL _ _ r | .shareR _ _ r | .shareExpL _ r | .shareExpR _ r => r.FirstOrderExp

/-- Bound `cut` channel of a frame, if any. -/
@[expose] def CtxFrame.spineCut : CtxFrame → Finset Chan
  | .cutL y _ _ | .cutR y _ _ => {y}
  | _ => ∅

@[simp] theorem CtxFrame.spineCut_parL (r : Process) : (CtxFrame.parL r).spineCut = ∅ := rfl
@[simp] theorem CtxFrame.spineCut_parR (l : Process) : (CtxFrame.parR l).spineCut = ∅ := rfl
@[simp] theorem CtxFrame.spineCut_cutL (y : Chan) (a : SessTy) (r : Process) :
    (CtxFrame.cutL y a r).spineCut = {y} := rfl
@[simp] theorem CtxFrame.spineCut_cutR (y : Chan) (a : SessTy) (l : Process) :
    (CtxFrame.cutR y a l).spineCut = {y} := rfl
@[simp] theorem CtxFrame.spineCut_shareL (m : ShareMode) (c : Chan) (r : Process) :
    (CtxFrame.shareL m c r).spineCut = ∅ := rfl
@[simp] theorem CtxFrame.spineCut_shareR (m : ShareMode) (c : Chan) (l : Process) :
    (CtxFrame.shareR m c l).spineCut = ∅ := rfl
@[simp] theorem CtxFrame.spineCut_shareExpL (c : Chan) (r : Process) :
    (CtxFrame.shareExpL c r).spineCut = ∅ := rfl
@[simp] theorem CtxFrame.spineCut_shareExpR (c : Chan) (l : Process) :
    (CtxFrame.shareExpR c l).spineCut = ∅ := rfl

/-- Linear evaluation context (list of outermost-first `CtxFrame`s). -/
abbrev LinearCtx : Type := List CtxFrame

/-- Plug a process into a `LinearCtx`. -/
@[expose] def LinearCtx.fill (E : LinearCtx) (body : Process) : Process :=
  E.foldr CtxFrame.fill body

/-- Permute all channels in a `LinearCtx`. -/
@[expose] def LinearCtx.perm (σ : Equiv.Perm Chan) (E : LinearCtx) : LinearCtx :=
  E.map (CtxFrame.perm σ)

/-- Permuting an empty linear context yields the empty linear context. -/
@[simp]
theorem LinearCtx.perm_nil (σ : Equiv.Perm Chan) : LinearCtx.perm σ [] = [] := rfl

/-- Permuting a cons linear context permutes the head frame and tail. -/
@[simp]
theorem LinearCtx.perm_cons (σ : Equiv.Perm Chan) (f : CtxFrame) (E : LinearCtx) :
    LinearCtx.perm σ (f :: E) = f.perm σ :: LinearCtx.perm σ E := rfl

/-- Permuting a concatenation of linear contexts distributes over `++`. -/
@[simp]
theorem LinearCtx.perm_append (σ : Equiv.Perm Chan) (E₁ E₂ : LinearCtx) :
    LinearCtx.perm σ (E₁ ++ E₂) = LinearCtx.perm σ E₁ ++ LinearCtx.perm σ E₂ :=
  List.map_append

/-- Permuting a linear context preserves its length. -/
@[simp]
theorem LinearCtx.length_perm (σ : Equiv.Perm Chan) (E : LinearCtx) :
    (LinearCtx.perm σ E).length = E.length :=
  List.length_map ..

/-- Total weight of frames in a `LinearCtx`. -/
@[expose] def LinearCtx.weight : LinearCtx → ℕ
  | [] => 0
  | f :: rest => f.weight + LinearCtx.weight rest

/-- Total `expUses` of frames in a `LinearCtx`. -/
@[expose] def LinearCtx.expUses : LinearCtx → ℕ
  | [] => 0
  | f :: rest => f.expUses + LinearCtx.expUses rest

/-- `FirstOrderExp` for all siblings in a `LinearCtx`. -/
@[expose] def LinearCtx.FirstOrderExp : LinearCtx → Prop
  | [] => True
  | f :: rest => f.FirstOrderExp ∧ LinearCtx.FirstOrderExp rest

/-- Set of channels bound by `cutL`/`cutR` frames along the spine of `E`. -/
@[expose, simp] def LinearCtx.spineCuts : LinearCtx → Finset Chan
  | [] => ∅
  | f :: rest => f.spineCut ∪ LinearCtx.spineCuts rest

@[simp]
theorem LinearCtx.fill_nil (body : Process) : LinearCtx.fill [] body = body := rfl

@[simp]
theorem LinearCtx.fill_cons (f : CtxFrame) (E : LinearCtx) (body : Process) :
    LinearCtx.fill (f :: E) body = f.fill (LinearCtx.fill E body) := rfl

/-- Weight of `E.fill body` splits additively. -/
@[simp]
theorem LinearCtx.weight_fill (E : LinearCtx) (body : Process) :
    (LinearCtx.fill E body).weight = LinearCtx.weight E + body.weight := by
  induction E with
  | nil => simp [LinearCtx.weight]
  | cons f rest ih =>
    cases f <;>
      simp [LinearCtx.weight, CtxFrame.weight, ih] <;> omega

/-- `expUses` of `E.fill body` splits additively. -/
@[simp]
theorem LinearCtx.expUses_fill (E : LinearCtx) (body : Process) :
    (LinearCtx.fill E body).expUses = LinearCtx.expUses E + body.expUses := by
  induction E with
  | nil => simp [LinearCtx.expUses]
  | cons f rest ih =>
    cases f <;>
      simp [LinearCtx.expUses, CtxFrame.expUses, ih] <;> omega

/-- `FirstOrderExp` of `E.fill body` splits into `E` and `body`. -/
theorem LinearCtx.firstOrderExp_fill_iff (E : LinearCtx) (body : Process) :
    (LinearCtx.fill E body).FirstOrderExp ↔ LinearCtx.FirstOrderExp E ∧ body.FirstOrderExp := by
  induction E with
  | nil => simp [LinearCtx.FirstOrderExp]
  | cons f rest ih =>
    cases f <;>
      simp [LinearCtx.FirstOrderExp, CtxFrame.FirstOrderExp, ih] <;> tauto

/-- Same-channel cell-sharing context: list of `(isLeft, sibling)` pairs. -/
abbrev PureShareCtx : Type := List (Bool × Process)

/-- Fill a `PureShareCtx` on cell channel `c` with either unlocked (`both`) or locked
(`left`/`right`) `share` modes. -/
@[expose, simp] def PureShareCtx.fill (c : Chan) (locked : Bool) :
    PureShareCtx → Process → Process
  | [], body => body
  | (true, r) :: rest, body =>
      .share (if locked then .left else .both) c (PureShareCtx.fill c locked rest body) r
  | (false, l) :: rest, body =>
      .share (if locked then .right else .both) c l (PureShareCtx.fill c locked rest body)

/-- Weight of a `PureShareCtx` (independent of `locked`). -/
@[expose] def PureShareCtx.weight : PureShareCtx → ℕ
  | [] => 0
  | (_, s) :: rest => 3 + s.weight + PureShareCtx.weight rest

/-- `expUses` of a `PureShareCtx`. -/
@[expose] def PureShareCtx.expUses : PureShareCtx → ℕ
  | [] => 0
  | (_, s) :: rest => s.expUses + PureShareCtx.expUses rest

/-- `FirstOrderExp` for all sibling threads in a `PureShareCtx`. -/
@[expose] def PureShareCtx.FirstOrderExp : PureShareCtx → Prop
  | [] => True
  | (_, s) :: rest => s.FirstOrderExp ∧ PureShareCtx.FirstOrderExp rest

/-- Weight of `S.fill c locked body` splits additively and is independent of `locked`. -/
@[simp]
theorem PureShareCtx.weight_fill (c : Chan) (locked : Bool) (S : PureShareCtx) (body : Process) :
    (PureShareCtx.fill c locked S body).weight = PureShareCtx.weight S + body.weight := by
  induction S with
  | nil => simp [PureShareCtx.weight]
  | cons pr rest ih =>
    cases pr with
    | mk b s =>
      cases b <;> simp [PureShareCtx.weight, ih] <;> omega

/-- `expUses` of `S.fill c locked body` splits additively. -/
@[simp]
theorem PureShareCtx.expUses_fill (c : Chan) (locked : Bool) (S : PureShareCtx) (body : Process) :
    (PureShareCtx.fill c locked S body).expUses = PureShareCtx.expUses S + body.expUses := by
  induction S with
  | nil => simp [PureShareCtx.expUses]
  | cons pr rest ih =>
    cases pr with
    | mk b s =>
      cases b <;> simp [PureShareCtx.expUses, ih] <;> omega

/-- `FirstOrderExp` of `S.fill c locked body` splits into `S` and `body`. -/
theorem PureShareCtx.firstOrderExp_fill_iff (c : Chan) (locked : Bool)
    (S : PureShareCtx) (body : Process) :
    (PureShareCtx.fill c locked S body).FirstOrderExp ↔
      PureShareCtx.FirstOrderExp S ∧ body.FirstOrderExp := by
  induction S with
  | nil => simp [PureShareCtx.FirstOrderExp]
  | cons pr rest ih =>
    cases pr with
    | mk b s =>
      cases b <;>
        simp [PureShareCtx.FirstOrderExp, ih] <;>
        tauto

/-! ### Single-Frame and Multi-Frame Context Typing -/

/-- Typing judgment for a single evaluation-context frame `f : Γ_in ↦ Γ_out`. -/
inductive FrameTyping : LCtx → LCtx → CtxFrame → Prop where
  /-- Left branch of `par`. -/
  | parL {Γ_m Δ : LCtx} {r : Process} :
      Typing Δ r → LCtx.Disjoint Γ_m Δ → FrameTyping Γ_m (Γ_m + Δ) (.parL r)
  /-- Right branch of `par`. -/
  | parR {Γ_m Δ : LCtx} {l : Process} :
      Typing Δ l → LCtx.Disjoint Δ Γ_m → FrameTyping Γ_m (Δ + Γ_m) (.parR l)
  /-- Left branch of `cut y a`. -/
  | cutL {Γ_m Δ : LCtx} {y : Chan} {a : SessTy} {r : Process} :
      Typing ((y, a.dual) ::ₘ Δ) r → y ∉ Γ_m.chans → y ∉ Δ.chans → LCtx.Disjoint Γ_m Δ →
      FrameTyping ((y, a) ::ₘ Γ_m) (Γ_m + Δ) (.cutL y a r)
  /-- Right branch of `cut y a`. -/
  | cutR {Γ_m Δ : LCtx} {y : Chan} {a : SessTy} {l : Process} :
      Typing ((y, a) ::ₘ Δ) l → y ∉ Δ.chans → y ∉ Γ_m.chans → LCtx.Disjoint Δ Γ_m →
      FrameTyping ((y, a.dual) ::ₘ Γ_m) (Δ + Γ_m) (.cutR y a l)
  /-- Left branch of `share .both c`. -/
  | shareBothL {Γ_m Δ : LCtx} {c : Chan} {a : SessTy} {r : Process} :
      a.IsDisposable → Typing ((c, .usage a.dual) ::ₘ Δ) r →
      c ∉ Γ_m.chans → c ∉ Δ.chans → LCtx.Disjoint Γ_m Δ →
      FrameTyping ((c, .usage a.dual) ::ₘ Γ_m) ((c, .usage a.dual) ::ₘ (Γ_m + Δ))
        (.shareL .both c r)
  /-- Right branch of `share .both c`. -/
  | shareBothR {Γ_m Δ : LCtx} {c : Chan} {a : SessTy} {l : Process} :
      a.IsDisposable → Typing ((c, .usage a.dual) ::ₘ Δ) l →
      c ∉ Δ.chans → c ∉ Γ_m.chans → LCtx.Disjoint Δ Γ_m →
      FrameTyping ((c, .usage a.dual) ::ₘ Γ_m) ((c, .usage a.dual) ::ₘ (Δ + Γ_m))
        (.shareR .both c l)
  /-- Left branch of `share .left c`. -/
  | shareLeftL {Γ_m Δ : LCtx} {c : Chan} {a : SessTy} {r : Process} :
      a.IsDisposable → Typing ((c, .usage a.dual) ::ₘ Δ) r →
      c ∉ Γ_m.chans → c ∉ Δ.chans → LCtx.Disjoint Γ_m Δ →
      FrameTyping ((c, .usageL a.dual) ::ₘ Γ_m) ((c, .usageL a.dual) ::ₘ (Γ_m + Δ))
        (.shareL .left c r)
  /-- Right branch of `share .left c`. -/
  | shareLeftR {Γ_m Δ : LCtx} {c : Chan} {a : SessTy} {l : Process} :
      a.IsDisposable → Typing ((c, .usageL a.dual) ::ₘ Δ) l →
      c ∉ Δ.chans → c ∉ Γ_m.chans → LCtx.Disjoint Δ Γ_m →
      FrameTyping ((c, .usage a.dual) ::ₘ Γ_m) ((c, .usageL a.dual) ::ₘ (Δ + Γ_m))
        (.shareR .left c l)
  /-- Left branch of `share .right c`. -/
  | shareRightL {Γ_m Δ : LCtx} {c : Chan} {a : SessTy} {r : Process} :
      a.IsDisposable → Typing ((c, .usageL a.dual) ::ₘ Δ) r →
      c ∉ Γ_m.chans → c ∉ Δ.chans → LCtx.Disjoint Γ_m Δ →
      FrameTyping ((c, .usage a.dual) ::ₘ Γ_m) ((c, .usageL a.dual) ::ₘ (Γ_m + Δ))
        (.shareL .right c r)
  /-- Right branch of `share .right c`. -/
  | shareRightR {Γ_m Δ : LCtx} {c : Chan} {a : SessTy} {l : Process} :
      a.IsDisposable → Typing ((c, .usage a.dual) ::ₘ Δ) l →
      c ∉ Δ.chans → c ∉ Γ_m.chans → LCtx.Disjoint Δ Γ_m →
      FrameTyping ((c, .usageL a.dual) ::ₘ Γ_m) ((c, .usageL a.dual) ::ₘ (Δ + Γ_m))
        (.shareR .right c l)
  /-- Left branch of `shareExp c`. -/
  | shareExpL {Γ_m Δ : LCtx} {c : Chan} {a : SessTy} {r : Process} :
      Typing ((c, .quest a) ::ₘ Δ) r →
      c ∉ Γ_m.chans → c ∉ Δ.chans → LCtx.Disjoint Γ_m Δ →
      FrameTyping ((c, .quest a) ::ₘ Γ_m) ((c, .quest a) ::ₘ (Γ_m + Δ)) (.shareExpL c r)
  /-- Right branch of `shareExp c`. -/
  | shareExpR {Γ_m Δ : LCtx} {c : Chan} {a : SessTy} {l : Process} :
      Typing ((c, .quest a) ::ₘ Δ) l →
      c ∉ Δ.chans → c ∉ Γ_m.chans → LCtx.Disjoint Δ Γ_m →
      FrameTyping ((c, .quest a) ::ₘ Γ_m) ((c, .quest a) ::ₘ (Δ + Γ_m)) (.shareExpR c l)

/-- Plugging a well-typed process into a single well-typed frame preserves typing. -/
theorem FrameTyping.fill_typing {Γ_in Γ_out : LCtx} {f : CtxFrame} {p : Process}
    (hf : FrameTyping Γ_in Γ_out f) (hp : Typing Γ_in p) :
    Typing Γ_out (f.fill p) := by
  cases hf with
  | parL hr hdisj => exact .par hp hr hdisj
  | parR hl hdisj => exact .par hl hp hdisj
  | cutL hr hy₁ hy₂ hdisj => exact .cut hp hr hy₁ hy₂ hdisj
  | cutR hl hy₁ hy₂ hdisj => exact .cut hl hp hy₁ hy₂ hdisj
  | shareBothL hdisp hr hc₁ hc₂ hdisj => exact .shareBoth hdisp hp hr hc₁ hc₂ hdisj
  | shareBothR hdisp hl hc₁ hc₂ hdisj => exact .shareBoth hdisp hl hp hc₁ hc₂ hdisj
  | shareLeftL hdisp hr hc₁ hc₂ hdisj => exact .shareLeft hdisp hp hr hc₁ hc₂ hdisj
  | shareLeftR hdisp hl hc₁ hc₂ hdisj => exact .shareLeft hdisp hl hp hc₁ hc₂ hdisj
  | shareRightL hdisp hr hc₁ hc₂ hdisj => exact .shareRight hdisp hp hr hc₁ hc₂ hdisj
  | shareRightR hdisp hl hc₁ hc₂ hdisj => exact .shareRight hdisp hl hp hc₁ hc₂ hdisj
  | shareExpL hr hc₁ hc₂ hdisj => exact .shareExp hp hr hc₁ hc₂ hdisj
  | shareExpR hl hc₁ hc₂ hdisj => exact .shareExp hl hp hc₁ hc₂ hdisj

/-- Every channel in the input context of a frame either escapes to `Γ_out` or is bound by `f`. -/
theorem FrameTyping.mem_in_chans {Γ_in Γ_out : LCtx} {f : CtxFrame}
    (hf : FrameTyping Γ_in Γ_out f) :
    ∀ z ∈ Γ_in.chans, z ∈ Γ_out.chans ∨ z ∈ f.spineCut := by
  cases hf with
  | parL _ _ | parR _ _ => intro z hz; exact Or.inl (by simp [hz])
  | cutL _ _ _ _ | cutR _ _ _ _ =>
    intro z hz
    rw [LCtx.chans_cons, Multiset.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inr (by simp [CtxFrame.spineCut])
    · exact Or.inl (by simp [hz])
  | shareBothL _ _ _ _ _ | shareBothR _ _ _ _ _
  | shareLeftL _ _ _ _ _ | shareLeftR _ _ _ _ _
  | shareRightL _ _ _ _ _ | shareRightR _ _ _ _ _
  | shareExpL _ _ _ _ | shareExpR _ _ _ _ =>
    intro z hz
    rw [LCtx.chans_cons, Multiset.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Or.inl (by simp)
    · exact Or.inl (by simp [hz])

/-- Shifting a single `FrameTyping` by an ambient context `Θ` disjoint from `Γ_out` and
`f.spineCut`. -/
theorem FrameTyping.add_ctx {Γ_in Γ_out Θ : LCtx} {f : CtxFrame}
    (hf : FrameTyping Γ_in Γ_out f)
    (hdisj : LCtx.Disjoint Θ Γ_out)
    (hspine : ∀ y ∈ f.spineCut, y ∉ Θ.chans) :
    FrameTyping (Θ + Γ_in) (Θ + Γ_out) f := by
  cases hf with
  | parL hr hΓ =>
    rw [LCtx.disjoint_add_right] at hdisj
    rw [← add_assoc]
    exact .parL hr (LCtx.disjoint_add_left.mpr ⟨hdisj.2, hΓ⟩)
  | @parR _ Δ _ hl hΓ =>
    rw [LCtx.disjoint_add_right] at hdisj
    have hcomm : Θ + (Δ + Γ_in) = Δ + (Θ + Γ_in) := by ac_rfl
    rw [hcomm]
    exact .parR hl (LCtx.disjoint_add_right.mpr ⟨hdisj.1.symm, hΓ⟩)
  | @cutL Γ_m Δ y _ _ hr hy₁ hy₂ hΓ =>
    rw [LCtx.disjoint_add_right] at hdisj
    have hyΘ : y ∉ Θ.chans := hspine y (by simp [CtxFrame.spineCut])
    rw [Multiset.add_cons, ← add_assoc]
    refine .cutL hr ?_ hy₂ (LCtx.disjoint_add_left.mpr ⟨hdisj.2, hΓ⟩)
    rw [LCtx.chans_add, Multiset.mem_add]
    exact fun h ↦ h.elim hyΘ hy₁
  | @cutR Γ_m Δ y _ _ hl hy₁ hy₂ hΓ =>
    rw [LCtx.disjoint_add_right] at hdisj
    have hyΘ : y ∉ Θ.chans := hspine y (by simp [CtxFrame.spineCut])
    rw [Multiset.add_cons]
    have hcomm : Θ + (Δ + Γ_m) = Δ + (Θ + Γ_m) := by ac_rfl
    rw [hcomm]
    refine .cutR hl hy₁ ?_ (LCtx.disjoint_add_right.mpr ⟨hdisj.1.symm, hΓ⟩)
    rw [LCtx.chans_add, Multiset.mem_add]
    exact fun h ↦ h.elim hyΘ hy₂
  | @shareBothL Γ_m Δ c _ _ hdisp hr hc₁ hc₂ hΓ =>
    have hcΘ : c ∉ Θ.chans := fun hc ↦ hdisj.not_mem_right hc (by simp)
    have hda : LCtx.Disjoint Θ (Γ_m + Δ) :=
      LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by
        rw [LCtx.chans_cons, Multiset.mem_cons]; exact Or.inr hm))
    rw [LCtx.disjoint_add_right] at hda
    rw [Multiset.add_cons, Multiset.add_cons, ← add_assoc]
    refine .shareBothL hdisp hr ?_ hc₂ (LCtx.disjoint_add_left.mpr ⟨hda.2, hΓ⟩)
    rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcΘ hc₁
  | @shareBothR Γ_m Δ c _ _ hdisp hl hc₁ hc₂ hΓ =>
    have hcΘ : c ∉ Θ.chans := fun hc ↦ hdisj.not_mem_right hc (by simp)
    have hda : LCtx.Disjoint Θ (Δ + Γ_m) :=
      LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by
        rw [LCtx.chans_cons, Multiset.mem_cons]; exact Or.inr hm))
    rw [LCtx.disjoint_add_right] at hda
    rw [Multiset.add_cons, Multiset.add_cons]
    have hcomm : Θ + (Δ + Γ_m) = Δ + (Θ + Γ_m) := by ac_rfl
    rw [hcomm]
    refine .shareBothR hdisp hl hc₁ ?_ (LCtx.disjoint_add_right.mpr ⟨hda.1.symm, hΓ⟩)
    rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcΘ hc₂
  | @shareLeftL Γ_m Δ c _ _ hdisp hr hc₁ hc₂ hΓ =>
    have hcΘ : c ∉ Θ.chans := fun hc ↦ hdisj.not_mem_right hc (by simp)
    have hda : LCtx.Disjoint Θ (Γ_m + Δ) :=
      LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by
        rw [LCtx.chans_cons, Multiset.mem_cons]; exact Or.inr hm))
    rw [LCtx.disjoint_add_right] at hda
    rw [Multiset.add_cons, Multiset.add_cons, ← add_assoc]
    refine .shareLeftL hdisp hr ?_ hc₂ (LCtx.disjoint_add_left.mpr ⟨hda.2, hΓ⟩)
    rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcΘ hc₁
  | @shareLeftR Γ_m Δ c _ _ hdisp hl hc₁ hc₂ hΓ =>
    have hcΘ : c ∉ Θ.chans := fun hc ↦ hdisj.not_mem_right hc (by simp)
    have hda : LCtx.Disjoint Θ (Δ + Γ_m) :=
      LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by
        rw [LCtx.chans_cons, Multiset.mem_cons]; exact Or.inr hm))
    rw [LCtx.disjoint_add_right] at hda
    rw [Multiset.add_cons, Multiset.add_cons]
    have hcomm : Θ + (Δ + Γ_m) = Δ + (Θ + Γ_m) := by ac_rfl
    rw [hcomm]
    refine .shareLeftR hdisp hl hc₁ ?_ (LCtx.disjoint_add_right.mpr ⟨hda.1.symm, hΓ⟩)
    rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcΘ hc₂
  | @shareRightL Γ_m Δ c _ _ hdisp hr hc₁ hc₂ hΓ =>
    have hcΘ : c ∉ Θ.chans := fun hc ↦ hdisj.not_mem_right hc (by simp)
    have hda : LCtx.Disjoint Θ (Γ_m + Δ) :=
      LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by
        rw [LCtx.chans_cons, Multiset.mem_cons]; exact Or.inr hm))
    rw [LCtx.disjoint_add_right] at hda
    rw [Multiset.add_cons, Multiset.add_cons, ← add_assoc]
    refine .shareRightL hdisp hr ?_ hc₂ (LCtx.disjoint_add_left.mpr ⟨hda.2, hΓ⟩)
    rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcΘ hc₁
  | @shareRightR Γ_m Δ c _ _ hdisp hl hc₁ hc₂ hΓ =>
    have hcΘ : c ∉ Θ.chans := fun hc ↦ hdisj.not_mem_right hc (by simp)
    have hda : LCtx.Disjoint Θ (Δ + Γ_m) :=
      LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by
        rw [LCtx.chans_cons, Multiset.mem_cons]; exact Or.inr hm))
    rw [LCtx.disjoint_add_right] at hda
    rw [Multiset.add_cons, Multiset.add_cons]
    have hcomm : Θ + (Δ + Γ_m) = Δ + (Θ + Γ_m) := by ac_rfl
    rw [hcomm]
    refine .shareRightR hdisp hl hc₁ ?_ (LCtx.disjoint_add_right.mpr ⟨hda.1.symm, hΓ⟩)
    rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcΘ hc₂
  | @shareExpL Γ_m Δ c _ _ hr hc₁ hc₂ hΓ =>
    have hcΘ : c ∉ Θ.chans := fun hc ↦ hdisj.not_mem_right hc (by simp)
    have hda : LCtx.Disjoint Θ (Γ_m + Δ) :=
      LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by
        rw [LCtx.chans_cons, Multiset.mem_cons]; exact Or.inr hm))
    rw [LCtx.disjoint_add_right] at hda
    rw [Multiset.add_cons, Multiset.add_cons, ← add_assoc]
    refine .shareExpL hr ?_ hc₂ (LCtx.disjoint_add_left.mpr ⟨hda.2, hΓ⟩)
    rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcΘ hc₁
  | @shareExpR Γ_m Δ c _ _ hl hc₁ hc₂ hΓ =>
    have hcΘ : c ∉ Θ.chans := fun hc ↦ hdisj.not_mem_right hc (by simp)
    have hda : LCtx.Disjoint Θ (Δ + Γ_m) :=
      LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by
        rw [LCtx.chans_cons, Multiset.mem_cons]; exact Or.inr hm))
    rw [LCtx.disjoint_add_right] at hda
    rw [Multiset.add_cons, Multiset.add_cons]
    have hcomm : Θ + (Δ + Γ_m) = Δ + (Θ + Γ_m) := by ac_rfl
    rw [hcomm]
    refine .shareExpR hl hc₁ ?_ (LCtx.disjoint_add_right.mpr ⟨hda.1.symm, hΓ⟩)
    rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hcΘ hc₂

/-- Multi-frame linear context typing built compositionally from `FrameTyping`. -/
inductive LinearCtxTyping : LCtx → LCtx → LinearCtx → Prop where
  /-- Empty context. -/
  | nil {Γ : LCtx} : LinearCtxTyping Γ Γ []
  /-- Prepend an outer frame `f` around inner context `E`. -/
  | cons {Γ_h Γ_m Γ_o : LCtx} {f : CtxFrame} {E : LinearCtx} :
      LinearCtxTyping Γ_h Γ_m E → FrameTyping Γ_m Γ_o f →
      LinearCtxTyping Γ_h Γ_o (f :: E)

/-- Every channel in the hole context `Γ_h` escapes to `Γ_o` or is bound on `E.spineCuts`. -/
theorem LinearCtxTyping.mem_hole_chans {Γ_h Γ_o : LCtx} {E : LinearCtx}
    (hE : LinearCtxTyping Γ_h Γ_o E) :
    ∀ z ∈ Γ_h.chans, z ∈ Γ_o.chans ∨ z ∈ LinearCtx.spineCuts E := by
  induction hE with
  | nil => intro z hz; exact Or.inl hz
  | cons _ hf ih =>
    intro z hz
    rcases ih z hz with hm | hsp
    · rcases hf.mem_in_chans z hm with ho | hfsp
      · exact Or.inl ho
      · exact Or.inr (by simp [LinearCtx.spineCuts, hfsp])
    · exact Or.inr (by simp [LinearCtx.spineCuts, hsp])

/-- Shifting a `LinearCtxTyping` by an extra ambient context `Θ`. -/
theorem LinearCtxTyping.add_ctx {Γ_h Γ_o Θ : LCtx} {E : LinearCtx}
    (hE : LinearCtxTyping Γ_h Γ_o E)
    (hdisj : LCtx.Disjoint Θ Γ_o)
    (hspine : ∀ y ∈ LinearCtx.spineCuts E, y ∉ Θ.chans) :
    LinearCtxTyping (Θ + Γ_h) (Θ + Γ_o) E := by
  induction hE with
  | nil => exact .nil
  | @cons Γ_m _ f _ _ hf ih =>
    have hf_sp : ∀ y ∈ f.spineCut, y ∉ Θ.chans :=
      fun y hy ↦ hspine y (by simp [LinearCtx.spineCuts, hy])
    have hdisj_m : LCtx.Disjoint Θ Γ_m := LCtx.Disjoint.mk (fun z hz hm ↦ by
      rcases hf.mem_in_chans z hm with ho | hfs
      · exact hdisj.not_mem_right hz ho
      · exact hf_sp z hfs hz)
    exact .cons (ih hdisj_m (fun y hy ↦ hspine y (by simp [LinearCtx.spineCuts, hy])))
      (hf.add_ctx hdisj hf_sp)

/-- Plugging a well-typed process into a well-typed `LinearCtx` preserves typing. -/
theorem LinearCtxTyping.fill_typing {Γ_h Γ_o : LCtx} {E : LinearCtx} {body : Process}
    (hE : LinearCtxTyping Γ_h Γ_o E) (hbody : Typing Γ_h body) :
    Typing Γ_o (LinearCtx.fill E body) := by
  induction hE with
  | nil => exact hbody
  | cons _ hf ih => exact hf.fill_typing ih

/-- Plugging a process with extra ambient context `Θ` (disjoint from `Γ_o` and `E.spineCuts`)
into a well-typed `LinearCtx` preserves typing. -/
theorem LinearCtxTyping.plug {Γ_h Γ_o Θ : LCtx} {E : LinearCtx} {body : Process}
    (hE : LinearCtxTyping Γ_h Γ_o E)
    (hbody : Typing (Θ + Γ_h) body)
    (hdisj : LCtx.Disjoint Θ Γ_o)
    (hspine : ∀ y ∈ LinearCtx.spineCuts E, y ∉ Θ.chans) :
    Typing (Θ + Γ_o) (LinearCtx.fill E body) :=
  (hE.add_ctx hdisj hspine).fill_typing hbody

/-- Typing of a same-channel cell-sharing tree `PureShareCtx`, indexed by the sum `Δ_s`
of sibling contexts (disjoint from `c`). -/
inductive PureShareCtxTyping (c : Chan) (a : SessTy) : LCtx → PureShareCtx → Prop where
  /-- Empty sharing tree contributes zero sibling channels. -/
  | nil : PureShareCtxTyping c a 0 []
  /-- Left branch of `share c` adds right sibling `r : (c, usage a.dual) ::ₘ Δ`. -/
  | consLeft {Δ_s Δ : LCtx} {S : PureShareCtx} {r : Process} :
      PureShareCtxTyping c a Δ_s S →
      Typing ((c, .usage a.dual) ::ₘ Δ) r →
      c ∉ Δ.chans → LCtx.Disjoint Δ_s Δ →
      PureShareCtxTyping c a (Δ_s + Δ) ((true, r) :: S)
  /-- Right branch of `share c` adds left sibling `l : (c, usage a.dual) ::ₘ Δ`. -/
  | consRight {Δ_s Δ : LCtx} {S : PureShareCtx} {l : Process} :
      PureShareCtxTyping c a Δ_s S →
      Typing ((c, .usage a.dual) ::ₘ Δ) l →
      c ∉ Δ.chans → LCtx.Disjoint Δ Δ_s →
      PureShareCtxTyping c a (Δ + Δ_s) ((false, l) :: S)

/-- `c` never appears in the sibling context `Δ_s` of a well-typed `PureShareCtx`. -/
theorem PureShareCtxTyping.not_mem_chans {c : Chan} {a : SessTy} {Δ_s : LCtx}
    {S : PureShareCtx} (hS : PureShareCtxTyping c a Δ_s S) : c ∉ Δ_s.chans := by
  induction hS with
  | nil => simp
  | consLeft _ _ hc _ ih =>
    rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim ih hc
  | consRight _ _ hc _ ih =>
    rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hc ih

/-- Plugging any process with context `(c, usage/usageL a.dual) ::ₘ Γ_h` into a well-typed
`PureShareCtx` yields context `(c, usage/usageL a.dual) ::ₘ (Γ_h + Δ_s)`. -/
theorem PureShareCtxTyping.plug {c : Chan} {a : SessTy} {Γ_h Δ_s : LCtx} {S : PureShareCtx}
    {locked : Bool} {body : Process}
    (hdisp : a.IsDisposable)
    (hS : PureShareCtxTyping c a Δ_s S)
    (hbody : Typing ((c, if locked then .usageL a.dual else .usage a.dual) ::ₘ Γ_h) body)
    (hcΓ : c ∉ Γ_h.chans)
    (hdisj : LCtx.Disjoint Γ_h Δ_s) :
    Typing ((c, if locked then .usageL a.dual else .usage a.dual) ::ₘ (Γ_h + Δ_s))
      (PureShareCtx.fill c locked S body) := by
  induction hS with
  | nil => simpa [PureShareCtx.fill] using hbody
  | @consLeft Δ_s' Δ _ _ hS' hr hcΔ hΔ ih =>
    rw [LCtx.disjoint_add_right] at hdisj
    have h1 := ih hdisj.1
    rw [← add_assoc]
    have hc_comb : c ∉ (Γ_h + Δ_s').chans := by
      rw [LCtx.chans_add, Multiset.mem_add]
      exact fun h ↦ h.elim hcΓ hS'.not_mem_chans
    cases locked
    · exact .shareBoth hdisp h1 hr hc_comb hcΔ (LCtx.disjoint_add_left.mpr ⟨hdisj.2, hΔ⟩)
    · exact .shareLeft hdisp h1 hr hc_comb hcΔ (LCtx.disjoint_add_left.mpr ⟨hdisj.2, hΔ⟩)
  | @consRight Δ_s' Δ _ _ hS' hl hcΔ hΔ ih =>
    rw [LCtx.disjoint_add_right] at hdisj
    have h1 := ih hdisj.2
    have hcomm : Γ_h + (Δ + Δ_s') = Δ + (Γ_h + Δ_s') := by ac_rfl
    rw [hcomm]
    have hc_comb : c ∉ (Γ_h + Δ_s').chans := by
      rw [LCtx.chans_add, Multiset.mem_add]
      exact fun h ↦ h.elim hcΓ hS'.not_mem_chans
    cases locked
    · exact .shareBoth hdisp hl h1 hcΔ hc_comb (LCtx.disjoint_add_right.mpr ⟨hdisj.1.symm, hΔ⟩)
    · exact .shareRight hdisp hl h1 hcΔ hc_comb (LCtx.disjoint_add_right.mpr ⟨hdisj.1.symm, hΔ⟩)

/-! ### Channel-Focused Context Extraction (`ExtractLinear`, `ExtractShare`) -/

/-- `ExtractLinear x p E act` extracts an active process `act` on channel `x` from `p` along a
linear context `E` whose siblings never mention `x` and whose bound `cut` channels are distinct
from `x` (possibly freshened along the spine). -/
inductive ExtractLinear (x : Chan) : Process → LinearCtx → Process → Prop where
  /-- Direct hit at the hole. -/
  | hole (p : Process) : ExtractLinear x p [] p
  /-- Descend into left branch of `par` (`x ∉ q.freeChans`). -/
  | parL {p q : Process} {E : LinearCtx} {act : Process} :
      x ∉ q.freeChans → ExtractLinear x p E act → ExtractLinear x (.par p q) (.parL q :: E) act
  /-- Descend into right branch of `par` (`x ∉ p.freeChans`). -/
  | parR {p q : Process} {E : LinearCtx} {act : Process} :
      x ∉ p.freeChans → ExtractLinear x q E act → ExtractLinear x (.par p q) (.parR p :: E) act
  /-- Descend into left branch of `cut y a` (`y ≠ x`, `x ∉ q.freeChans`). -/
  | cutL {y : Chan} {a : SessTy} {p q : Process} {E : LinearCtx} {act : Process} :
      y ≠ x → x ∉ q.freeChans → ExtractLinear x p E act →
      ExtractLinear x (.cut y a p q) (.cutL y a q :: E) act
  /-- Descend into left branch of `cut y a` while freshening `y` to `w`. -/
  | cutL_swap {y w : Chan} {a : SessTy} {p q : Process} {E : LinearCtx} {act : Process} :
      y ≠ x → w ≠ x → x ∉ q.freeChans → w ∉ p.freeChans → w ∉ q.freeChans →
      ExtractLinear x (p.perm (Equiv.swap y w)) E act →
      ExtractLinear x (.cut y a p q) (.cutL w a (q.perm (Equiv.swap y w)) :: E) act
  /-- Descend into right branch of `cut y a` (`y ≠ x`, `x ∉ p.freeChans`). -/
  | cutR {y : Chan} {a : SessTy} {p q : Process} {E : LinearCtx} {act : Process} :
      y ≠ x → x ∉ p.freeChans → ExtractLinear x q E act →
      ExtractLinear x (.cut y a p q) (.cutR y a p :: E) act
  /-- Descend into right branch of `cut y a` while freshening `y` to `w`. -/
  | cutR_swap {y w : Chan} {a : SessTy} {p q : Process} {E : LinearCtx} {act : Process} :
      y ≠ x → w ≠ x → x ∉ p.freeChans → w ∉ p.freeChans → w ∉ q.freeChans →
      ExtractLinear x (q.perm (Equiv.swap y w)) E act →
      ExtractLinear x (.cut y a p q) (.cutR w a (p.perm (Equiv.swap y w)) :: E) act
  /-- Descend into left branch of `share m c` (`c ≠ x`, `x ∉ q.freeChans`). -/
  | shareL {m : ShareMode} {c : Chan} {p q : Process} {E : LinearCtx} {act : Process} :
      c ≠ x → x ∉ q.freeChans → ExtractLinear x p E act →
      ExtractLinear x (.share m c p q) (.shareL m c q :: E) act
  /-- Descend into right branch of `share m c` (`c ≠ x`, `x ∉ p.freeChans`). -/
  | shareR {m : ShareMode} {c : Chan} {p q : Process} {E : LinearCtx} {act : Process} :
      c ≠ x → x ∉ p.freeChans → ExtractLinear x q E act →
      ExtractLinear x (.share m c p q) (.shareR m c p :: E) act
  /-- Descend into left branch of `shareExp c` (`c ≠ x`, `x ∉ q.freeChans`). -/
  | shareExpL {c : Chan} {p q : Process} {E : LinearCtx} {act : Process} :
      c ≠ x → x ∉ q.freeChans → ExtractLinear x p E act →
      ExtractLinear x (.shareExp c p q) (.shareExpL c q :: E) act
  /-- Descend into right branch of `shareExp c` (`c ≠ x`, `x ∉ p.freeChans`). -/
  | shareExpR {c : Chan} {p q : Process} {E : LinearCtx} {act : Process} :
      c ≠ x → x ∉ p.freeChans → ExtractLinear x q E act →
      ExtractLinear x (.shareExp c p q) (.shareExpR c p :: E) act

/-- `ExtractLinear` preserves weight additively. -/
theorem ExtractLinear.weight_eq {x : Chan} {p : Process} {E : LinearCtx} {act : Process}
    (h : ExtractLinear x p E act) :
    LinearCtx.weight E + act.weight = p.weight := by
  induction h with
  | hole _ => simp [LinearCtx.weight]
  | parL _ _ ih | parR _ _ ih | cutL _ _ _ ih | cutR _ _ _ ih
  | shareL _ _ _ ih | shareR _ _ _ ih | shareExpL _ _ _ ih | shareExpR _ _ _ ih =>
    simp [LinearCtx.weight, CtxFrame.weight] at ih ⊢; omega
  | cutL_swap _ _ _ _ _ _ ih | cutR_swap _ _ _ _ _ _ ih =>
    simp [LinearCtx.weight, CtxFrame.weight] at ih ⊢; omega

/-- `ExtractLinear` preserves `expUses` additively. -/
theorem ExtractLinear.expUses_eq {x : Chan} {p : Process} {E : LinearCtx} {act : Process}
    (h : ExtractLinear x p E act) :
    LinearCtx.expUses E + act.expUses = p.expUses := by
  induction h with
  | hole _ => simp [LinearCtx.expUses]
  | parL _ _ ih | parR _ _ ih | cutL _ _ _ ih | cutR _ _ _ ih
  | shareL _ _ _ ih | shareR _ _ _ ih | shareExpL _ _ _ ih | shareExpR _ _ _ ih =>
    simp [LinearCtx.expUses, CtxFrame.expUses] at ih ⊢; omega
  | cutL_swap _ _ _ _ _ _ ih | cutR_swap _ _ _ _ _ _ ih =>
    simp [LinearCtx.expUses, CtxFrame.expUses] at ih ⊢; omega

/-- `ExtractLinear` preserves `FirstOrderExp`. -/
theorem ExtractLinear.firstOrderExp {x : Chan} {p : Process} {E : LinearCtx} {act : Process}
    (h : ExtractLinear x p E act) (hfo : p.FirstOrderExp) :
    LinearCtx.FirstOrderExp E ∧ act.FirstOrderExp := by
  induction h with
  | hole _ => exact ⟨trivial, hfo⟩
  | parL _ _ ih | cutL _ _ _ ih | shareL _ _ _ ih | shareExpL _ _ _ ih =>
    have ⟨hE, ha⟩ := ih hfo.1; exact ⟨⟨hfo.2, hE⟩, ha⟩
  | parR _ _ ih | cutR _ _ _ ih | shareR _ _ _ ih | shareExpR _ _ _ ih =>
    have ⟨hE, ha⟩ := ih hfo.2; exact ⟨⟨hfo.1, hE⟩, ha⟩
  | cutL_swap _ _ _ _ _ _ ih =>
    have ⟨hE, ha⟩ := ih (hfo.1.perm _); exact ⟨⟨hfo.2.perm _, hE⟩, ha⟩
  | cutR_swap _ _ _ _ _ _ ih =>
    have ⟨hE, ha⟩ := ih (hfo.2.perm _); exact ⟨⟨hfo.1.perm _, hE⟩, ha⟩

/-- Multiset cancellation helper for extracting `(x, a)` from `Γ₁ + Γ₂` when `(x, a) ∉ Γ₂`. -/
theorem multiset_cons_eq_add_left {α : Type*} {a : α} {s t₁ t₂ : Multiset α}
    (h : a ::ₘ s = t₁ + t₂) (hnot : a ∉ t₂) :
    ∃ t₁', t₁ = a ::ₘ t₁' ∧ s = t₁' + t₂ := by
  have hmem : a ∈ t₁ + t₂ := by rw [← h]; simp
  rw [Multiset.mem_add] at hmem
  rcases hmem with hm | hm
  · obtain ⟨t₁', rfl⟩ := Multiset.exists_cons_of_mem hm
    rw [Multiset.cons_add] at h
    exact ⟨t₁', rfl, Multiset.cons_inj_right _ |>.mp h⟩
  · exact absurd hm hnot

/-- Multiset cancellation helper for extracting `(x, a)` from `Γ₁ + Γ₂` when `(x, a) ∉ Γ₁`. -/
theorem multiset_cons_eq_add_right {α : Type*} {a : α} {s t₁ t₂ : Multiset α}
    (h : a ::ₘ s = t₁ + t₂) (hnot : a ∉ t₁) :
    ∃ t₂', t₂ = a ::ₘ t₂' ∧ s = t₁ + t₂' := by
  rw [add_comm] at h
  obtain ⟨t₂', ht₂, hs⟩ := multiset_cons_eq_add_left h hnot
  exact ⟨t₂', ht₂, by rwa [add_comm] at hs⟩

/-- Cancel a shared head channel `(x, a)` from an `LCtx` equality when `x ∉ Γ₂.chans`. -/
theorem lctx_cons_cancel {x : Chan} {a b : SessTy} {Γ₁ Γ₂ : LCtx}
    (heq : (x, a) ::ₘ Γ₁ = (x, b) ::ₘ Γ₂) (h₂ : x ∉ Γ₂.chans) :
    a = b ∧ Γ₁ = Γ₂ := by
  have hmem : (x, a) ∈ (x, b) ::ₘ Γ₂ := by rw [← heq]; simp
  rw [Multiset.mem_cons] at hmem
  rcases hmem with hpair | hrest
  · cases hpair
    exact ⟨rfl, Multiset.cons_inj_right _ |>.mp heq⟩
  · exact absurd (Multiset.mem_map.mpr ⟨(x, a), hrest, rfl⟩) h₂

private theorem multiset_cons_eq_cons_add_left {x y : Chan} {a b : SessTy} {Γ Γ₁ Γ₂ : LCtx}
    (h : (x, a) ::ₘ Γ = (y, b) ::ₘ (Γ₁ + Γ₂)) (hne : y ≠ x) (hx₂ : x ∉ Γ₂.chans) :
    ∃ Γ₁', Γ₁ = (x, a) ::ₘ Γ₁' ∧ Γ = (y, b) ::ₘ (Γ₁' + Γ₂) := by
  have hmem : (x, a) ∈ (y, b) ::ₘ (Γ₁ + Γ₂) := by rw [← h]; simp
  rw [Multiset.mem_cons] at hmem
  rcases hmem with hpair | hadd
  · cases hpair; exact absurd rfl hne
  · rw [Multiset.mem_add] at hadd
    rcases hadd with hm | hm
    · obtain ⟨Γ₁', rfl⟩ := Multiset.exists_cons_of_mem hm
      have h' : (x, a) ::ₘ Γ = (x, a) ::ₘ ((y, b) ::ₘ (Γ₁' + Γ₂)) := by
        rw [h, Multiset.cons_add, Multiset.cons_swap]
      exact ⟨Γ₁', rfl, Multiset.cons_inj_right _ |>.mp h'⟩
    · exact absurd (Multiset.mem_map.mpr ⟨(x, a), hm, rfl⟩) hx₂

private theorem multiset_cons_eq_cons_add_right {x y : Chan} {a b : SessTy} {Γ Γ₁ Γ₂ : LCtx}
    (h : (x, a) ::ₘ Γ = (y, b) ::ₘ (Γ₁ + Γ₂)) (hne : y ≠ x) (hx₁ : x ∉ Γ₁.chans) :
    ∃ Γ₂', Γ₂ = (x, a) ::ₘ Γ₂' ∧ Γ = (y, b) ::ₘ (Γ₁ + Γ₂') := by
  rw [add_comm] at h
  obtain ⟨Γ₂', hΓ₂, hΓ⟩ := multiset_cons_eq_cons_add_left h hne hx₁
  exact ⟨Γ₂', hΓ₂, by rwa [add_comm] at hΓ⟩

private theorem mem_chans_of_mem {x : Chan} {t : SessTy} {Γ : LCtx} (h : (x, t) ∈ Γ) :
    x ∈ Γ.chans :=
  Multiset.mem_map.mpr ⟨(x, t), h, rfl⟩

/-- **Channel-Separated Linear Context Decomposition**:
If `ExtractLinear x p E act` and `Typing ((x, t) ::ₘ Γ) p` (with `x ∉ Γ.chans`), then `E`
passes `(x, t)` straight through untouched: there exists `Γ_h` with `x ∉ Γ_h.chans`,
`LinearCtxTyping Γ_h Γ E`, and `Typing ((x, t) ::ₘ Γ_h) act`. -/
theorem ExtractLinear.typing_split {x : Chan} {t : SessTy} {Γ : LCtx} {p : Process}
    {E : LinearCtx} {act : Process}
    (hex : ExtractLinear x p E act)
    (htyp : Typing ((x, t) ::ₘ Γ) p) (hxΓ : x ∉ Γ.chans) :
    ∃ Γ_h, LinearCtxTyping Γ_h Γ E ∧ Typing ((x, t) ::ₘ Γ_h) act ∧ x ∉ Γ_h.chans := by
  induction hex generalizing Γ with
  | hole _ => exact ⟨Γ, .nil, htyp, hxΓ⟩
  | parL hxq _ ih =>
    generalize hΔ : ((x, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | par hp hq hdisj =>
      have hx₂ : (x, t) ∉ _ := fun hm ↦ hxq (hq.mem_freeChans x (mem_chans_of_mem hm))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_add_left hΔ hx₂
      have hx₁' : x ∉ LCtx.chans Γ₁' := fun hm ↦ hxΓ (by simp [hm])
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hp hx₁'
      exact ⟨Γ_h, .cons hE (.parL hq (LCtx.Disjoint.mk (fun c hc ↦
        hdisj.not_mem_right (by simp [hc])))), hact, hxh⟩
  | parR hxp _ ih =>
    generalize hΔ : ((x, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | par hp hq hdisj =>
      have hx₁ : (x, t) ∉ _ := fun hm ↦ hxp (hp.mem_freeChans x (mem_chans_of_mem hm))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_add_right hΔ hx₁
      have hx₂' : x ∉ LCtx.chans Γ₂' := fun hm ↦ hxΓ (by simp [hm])
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hq hx₂'
      exact ⟨Γ_h, .cons hE (.parR hp (LCtx.Disjoint.mk (fun c hc hm ↦
        hdisj.not_mem_right hc (by simp [hm])))), hact, hxh⟩
  | @cutL y a _ _ _ _ hne hxq _ ih =>
    generalize hΔ : ((x, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hx₂ : (x, t) ∉ Γ₂ := fun hm ↦
        hxq (hq.mem_freeChans x (by simp [mem_chans_of_mem hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_add_left hΔ hx₂
      have hx₁' : x ∉ LCtx.chans ((y, a) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxy ↦ hne hxy.symm) (fun hm ↦ hxΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hp
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hp hx₁'
      exact ⟨Γ_h, .cons hE (.cutL hq (fun hm ↦ hy₁ (by simp [hm])) hy₂
        (LCtx.Disjoint.mk (fun c hc ↦ hdisj.not_mem_right (by simp [hc])))), hact, hxh⟩
  | @cutL_swap y w a p₀ q₀ E₀ act₀ hyx hwx hxq hwp hwq _ ih =>
    generalize hΔ : ((x, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hx₂ : (x, t) ∉ Γ₂ := fun hm ↦
        hxq (hq.mem_freeChans x (by simp [mem_chans_of_mem hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_add_left hΔ hx₂
      have hw₁ : w ∉ LCtx.chans ((x, t) ::ₘ Γ₁') := fun hm ↦
        hwp (hp.mem_freeChans w (by
          simp only [LCtx.chans_cons, Multiset.mem_cons] at hm ⊢; exact Or.inr hm))
      have hw₁' : w ∉ LCtx.chans Γ₁' := fun hm ↦ hw₁ (by simp [hm])
      have hw₂ : w ∉ LCtx.chans Γ₂ := fun hm ↦ hwq (hq.mem_freeChans w (by simp [hm]))
      have hp' := hp.perm (Equiv.swap y w)
      rw [LCtx.mapChans_cons, Equiv.swap_apply_left, LCtx.mapChans_swap_of_not_mem hy₁ hw₁,
          Multiset.cons_swap] at hp'
      have hq' := hq.perm (Equiv.swap y w)
      rw [LCtx.mapChans_cons, Equiv.swap_apply_left, LCtx.mapChans_swap_of_not_mem hy₂ hw₂] at hq'
      have hx₁' : x ∉ LCtx.chans ((w, a) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxw ↦ hwx hxw.symm) (fun hm ↦ hxΓ (by simp [hm]))
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hp' hx₁'
      exact ⟨Γ_h, .cons hE (.cutL hq' hw₁' hw₂
        (LCtx.Disjoint.mk (fun c hc ↦ hdisj.not_mem_right (by simp [hc])))), hact, hxh⟩
  | @cutR y a _ _ _ _ hne hxp _ ih =>
    generalize hΔ : ((x, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hx₁ : (x, t) ∉ Γ₁ := fun hm ↦
        hxp (hp.mem_freeChans x (by simp [mem_chans_of_mem hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_add_right hΔ hx₁
      have hx₂' : x ∉ LCtx.chans ((y, a.dual) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxy ↦ hne hxy.symm) (fun hm ↦ hxΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hq
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hq hx₂'
      exact ⟨Γ_h, .cons hE (.cutR hp hy₁ (fun hm ↦ hy₂ (by simp [hm]))
        (LCtx.Disjoint.mk (fun c hc hm ↦ hdisj.not_mem_right hc (by simp [hm])))), hact, hxh⟩
  | @cutR_swap y w a p₀ q₀ E₀ act₀ hyx hwx hxp hwp hwq _ ih =>
    generalize hΔ : ((x, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hx₁ : (x, t) ∉ Γ₁ := fun hm ↦
        hxp (hp.mem_freeChans x (by simp [mem_chans_of_mem hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_add_right hΔ hx₁
      have hw₁ : w ∉ LCtx.chans Γ₁ := fun hm ↦ hwp (hp.mem_freeChans w (by simp [hm]))
      have hw₂ : w ∉ LCtx.chans ((x, t) ::ₘ Γ₂') := fun hm ↦
        hwq (hq.mem_freeChans w (by
          simp only [LCtx.chans_cons, Multiset.mem_cons] at hm ⊢; exact Or.inr hm))
      have hw₂' : w ∉ LCtx.chans Γ₂' := fun hm ↦ hw₂ (by simp [hm])
      have hp' := hp.perm (Equiv.swap y w)
      rw [LCtx.mapChans_cons, Equiv.swap_apply_left, LCtx.mapChans_swap_of_not_mem hy₁ hw₁] at hp'
      have hq' := hq.perm (Equiv.swap y w)
      rw [LCtx.mapChans_cons, Equiv.swap_apply_left, LCtx.mapChans_swap_of_not_mem hy₂ hw₂,
          Multiset.cons_swap] at hq'
      have hx₂' : x ∉ LCtx.chans ((w, a.dual) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxw ↦ hwx hxw.symm) (fun hm ↦ hxΓ (by simp [hm]))
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hq' hx₂'
      exact ⟨Γ_h, .cons hE (.cutR hp' hw₁ hw₂'
        (LCtx.Disjoint.mk (fun c hc hm ↦ hdisj.not_mem_right hc (by simp [hm])))), hact, hxh⟩
  | @shareL _ c _ _ _ _ hne hxq _ ih =>
    generalize hΔ : ((x, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareBoth Γ₁ Γ₂ _ a _ _ hdisp hp hq hc₁ hc₂ hdisj =>
      have hx₂ : x ∉ LCtx.chans Γ₂ := fun hm ↦ hxq (hq.mem_freeChans x (by simp [hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_cons_add_left hΔ hne hx₂
      have hx₁' : x ∉ LCtx.chans ((c, a.dual.usage) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxc ↦ hne hxc.symm) (fun hm ↦ hxΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hp
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hp hx₁'
      exact ⟨Γ_h, .cons hE (.shareBothL hdisp hq (fun hm ↦ hc₁ (by simp [hm])) hc₂
        (LCtx.Disjoint.mk (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hact, hxh⟩
    | @shareLeft Γ₁ Γ₂ _ a _ _ hdisp hp hq hc₁ hc₂ hdisj =>
      have hx₂ : x ∉ LCtx.chans Γ₂ := fun hm ↦ hxq (hq.mem_freeChans x (by simp [hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_cons_add_left hΔ hne hx₂
      have hx₁' : x ∉ LCtx.chans ((c, a.dual.usageL) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxc ↦ hne hxc.symm) (fun hm ↦ hxΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hp
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hp hx₁'
      exact ⟨Γ_h, .cons hE (.shareLeftL hdisp hq (fun hm ↦ hc₁ (by simp [hm])) hc₂
        (LCtx.Disjoint.mk (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hact, hxh⟩
    | @shareRight Γ₁ Γ₂ _ a _ _ hdisp hp hq hc₁ hc₂ hdisj =>
      have hx₂ : x ∉ LCtx.chans Γ₂ := fun hm ↦ hxq (hq.mem_freeChans x (by simp [hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_cons_add_left hΔ hne hx₂
      have hx₁' : x ∉ LCtx.chans ((c, a.dual.usage) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxc ↦ hne hxc.symm) (fun hm ↦ hxΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hp
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hp hx₁'
      exact ⟨Γ_h, .cons hE (.shareRightL hdisp hq (fun hm ↦ hc₁ (by simp [hm])) hc₂
        (LCtx.Disjoint.mk (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hact, hxh⟩
  | @shareR _ c _ _ _ _ hne hxp _ ih =>
    generalize hΔ : ((x, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareBoth Γ₁ Γ₂ _ a _ _ hdisp hp hq hc₁ hc₂ hdisj =>
      have hx₁ : x ∉ LCtx.chans Γ₁ := fun hm ↦ hxp (hp.mem_freeChans x (by simp [hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_cons_add_right hΔ hne hx₁
      have hx₂' : x ∉ LCtx.chans ((c, a.dual.usage) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxc ↦ hne hxc.symm) (fun hm ↦ hxΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hq
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hq hx₂'
      exact ⟨Γ_h, .cons hE (.shareBothR hdisp hp hc₁ (fun hm ↦ hc₂ (by simp [hm]))
        (LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))), hact, hxh⟩
    | @shareLeft Γ₁ Γ₂ _ a _ _ hdisp hp hq hc₁ hc₂ hdisj =>
      have hx₁ : x ∉ LCtx.chans Γ₁ := fun hm ↦ hxp (hp.mem_freeChans x (by simp [hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_cons_add_right hΔ hne hx₁
      have hx₂' : x ∉ LCtx.chans ((c, a.dual.usage) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxc ↦ hne hxc.symm) (fun hm ↦ hxΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hq
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hq hx₂'
      exact ⟨Γ_h, .cons hE (.shareLeftR hdisp hp hc₁ (fun hm ↦ hc₂ (by simp [hm]))
        (LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))), hact, hxh⟩
    | @shareRight Γ₁ Γ₂ _ a _ _ hdisp hp hq hc₁ hc₂ hdisj =>
      have hx₁ : x ∉ LCtx.chans Γ₁ := fun hm ↦ hxp (hp.mem_freeChans x (by simp [hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_cons_add_right hΔ hne hx₁
      have hx₂' : x ∉ LCtx.chans ((c, a.dual.usageL) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxc ↦ hne hxc.symm) (fun hm ↦ hxΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hq
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hq hx₂'
      exact ⟨Γ_h, .cons hE (.shareRightR hdisp hp hc₁ (fun hm ↦ hc₂ (by simp [hm]))
        (LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))), hact, hxh⟩
  | @shareExpL c _ _ _ _ hne hxq _ ih =>
    generalize hΔ : ((x, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareExp Γ₁ Γ₂ _ a _ _ hp hq hc₁ hc₂ hdisj =>
      have hx₂ : x ∉ LCtx.chans Γ₂ := fun hm ↦ hxq (hq.mem_freeChans x (by simp [hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_cons_add_left hΔ hne hx₂
      have hx₁' : x ∉ LCtx.chans ((c, a.quest) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxc ↦ hne hxc.symm) (fun hm ↦ hxΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hp
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hp hx₁'
      exact ⟨Γ_h, .cons hE (.shareExpL hq (fun hm ↦ hc₁ (by simp [hm])) hc₂
        (LCtx.Disjoint.mk (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hact, hxh⟩
  | @shareExpR c _ _ _ _ hne hxp _ ih =>
    generalize hΔ : ((x, t) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareExp Γ₁ Γ₂ _ a _ _ hp hq hc₁ hc₂ hdisj =>
      have hx₁ : x ∉ LCtx.chans Γ₁ := fun hm ↦ hxp (hp.mem_freeChans x (by simp [hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_cons_add_right hΔ hne hx₁
      have hx₂' : x ∉ LCtx.chans ((c, a.quest) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hxc ↦ hne hxc.symm) (fun hm ↦ hxΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hq
      obtain ⟨Γ_h, hE, hact, hxh⟩ := ih hq hx₂'
      exact ⟨Γ_h, .cons hE (.shareExpR hp hc₁ (fun hm ↦ hc₂ (by simp [hm]))
        (LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))), hact, hxh⟩

/-- `ExtractShare c locked p E S act` extracts an active cell operation `act` on channel `c`
from `p`, splitting ambient frames into `E : LinearCtx` and same-channel sharing frames into
`S : PureShareCtx`. -/
inductive ExtractShare (c : Chan) (locked : Bool) :
    Process → LinearCtx → PureShareCtx → Process → Prop where
  /-- Base linear extraction on `c`. -/
  | base {p : Process} {E : LinearCtx} {act : Process} :
      ExtractLinear c p E act → ExtractShare c locked p E [] act
  /-- Left branch of `share c` (mode matches `locked`). -/
  | shareSameL {p q : Process} {E : LinearCtx} {S : PureShareCtx} {act : Process} :
      ExtractShare c locked p E S act →
      (∀ y ∈ LinearCtx.spineCuts E, y ∉ q.freeChans) →
      ExtractShare c locked (.share (if locked then .left else .both) c p q)
        E ((true, q) :: S) act
  /-- Right branch of `share c` (mode matches `locked`). -/
  | shareSameR {p q : Process} {E : LinearCtx} {S : PureShareCtx} {act : Process} :
      ExtractShare c locked q E S act →
      (∀ y ∈ LinearCtx.spineCuts E, y ∉ p.freeChans) →
      ExtractShare c locked (.share (if locked then .right else .both) c p q)
        E ((false, p) :: S) act
  /-- Outer `parL` frame (`c ∉ q.freeChans`). -/
  | parL {p q : Process} {E : LinearCtx} {S : PureShareCtx} {act : Process} :
      c ∉ q.freeChans → ExtractShare c locked p E S act →
      ExtractShare c locked (.par p q) (.parL q :: E) S act
  /-- Outer `parR` frame (`c ∉ p.freeChans`). -/
  | parR {p q : Process} {E : LinearCtx} {S : PureShareCtx} {act : Process} :
      c ∉ p.freeChans → ExtractShare c locked q E S act →
      ExtractShare c locked (.par p q) (.parR p :: E) S act
  /-- Outer `cutL` frame (`y ≠ c`, `c ∉ q.freeChans`). -/
  | cutL {y : Chan} {a : SessTy} {p q : Process} {E : LinearCtx} {S : PureShareCtx}
      {act : Process} :
      y ≠ c → c ∉ q.freeChans → ExtractShare c locked p E S act →
      ExtractShare c locked (.cut y a p q) (.cutL y a q :: E) S act
  /-- Outer `cutL` frame freshening `y` to `w`. -/
  | cutL_swap {y w : Chan} {a : SessTy} {p q : Process} {E : LinearCtx} {S : PureShareCtx}
      {act : Process} :
      y ≠ c → w ≠ c → c ∉ q.freeChans → w ∉ p.freeChans → w ∉ q.freeChans →
      ExtractShare c locked (p.perm (Equiv.swap y w)) E S act →
      ExtractShare c locked (.cut y a p q) (.cutL w a (q.perm (Equiv.swap y w)) :: E) S act
  /-- Outer `cutR` frame (`y ≠ c`, `c ∉ p.freeChans`). -/
  | cutR {y : Chan} {a : SessTy} {p q : Process} {E : LinearCtx} {S : PureShareCtx}
      {act : Process} :
      y ≠ c → c ∉ p.freeChans → ExtractShare c locked q E S act →
      ExtractShare c locked (.cut y a p q) (.cutR y a p :: E) S act
  /-- Outer `cutR` frame freshening `y` to `w`. -/
  | cutR_swap {y w : Chan} {a : SessTy} {p q : Process} {E : LinearCtx} {S : PureShareCtx}
      {act : Process} :
      y ≠ c → w ≠ c → c ∉ p.freeChans → w ∉ p.freeChans → w ∉ q.freeChans →
      ExtractShare c locked (q.perm (Equiv.swap y w)) E S act →
      ExtractShare c locked (.cut y a p q) (.cutR w a (p.perm (Equiv.swap y w)) :: E) S act
  /-- Outer `shareL` on `d ≠ c`. -/
  | shareOtherL {m : ShareMode} {d : Chan} {p q : Process} {E : LinearCtx} {S : PureShareCtx}
      {act : Process} :
      d ≠ c → c ∉ q.freeChans → ExtractShare c locked p E S act →
      ExtractShare c locked (.share m d p q) (.shareL m d q :: E) S act
  /-- Outer `shareR` on `d ≠ c`. -/
  | shareOtherR {m : ShareMode} {d : Chan} {p q : Process} {E : LinearCtx} {S : PureShareCtx}
      {act : Process} :
      d ≠ c → c ∉ p.freeChans → ExtractShare c locked q E S act →
      ExtractShare c locked (.share m d p q) (.shareR m d p :: E) S act
  /-- Outer `shareExpL` on `d ≠ c`. -/
  | shareExpL {d : Chan} {p q : Process} {E : LinearCtx} {S : PureShareCtx} {act : Process} :
      d ≠ c → c ∉ q.freeChans → ExtractShare c locked p E S act →
      ExtractShare c locked (.shareExp d p q) (.shareExpL d q :: E) S act
  /-- Outer `shareExpR` on `d ≠ c`. -/
  | shareExpR {d : Chan} {p q : Process} {E : LinearCtx} {S : PureShareCtx} {act : Process} :
      d ≠ c → c ∉ p.freeChans → ExtractShare c locked q E S act →
      ExtractShare c locked (.shareExp d p q) (.shareExpR d p :: E) S act

/-- `ExtractShare` preserves weight additively across `E`, `S`, and `act`. -/
theorem ExtractShare.weight_eq {c : Chan} {locked : Bool} {p : Process}
    {E : LinearCtx} {S : PureShareCtx} {act : Process}
    (h : ExtractShare c locked p E S act) :
    LinearCtx.weight E + PureShareCtx.weight S + act.weight = p.weight := by
  induction h with
  | base hex =>
    have := hex.weight_eq
    simp only [PureShareCtx.weight]; omega
  | shareSameL _ _ ih | shareSameR _ _ ih =>
    simp [PureShareCtx.weight] at ih ⊢; omega
  | parL _ _ ih | parR _ _ ih | cutL _ _ _ ih | cutR _ _ _ ih
  | shareOtherL _ _ _ ih | shareOtherR _ _ _ ih | shareExpL _ _ _ ih | shareExpR _ _ _ ih =>
    simp [LinearCtx.weight, CtxFrame.weight] at ih ⊢; omega
  | cutL_swap _ _ _ _ _ _ ih | cutR_swap _ _ _ _ _ _ ih =>
    simp [LinearCtx.weight, CtxFrame.weight] at ih ⊢; omega

/-- `ExtractShare` preserves `expUses` additively across `E`, `S`, and `act`. -/
theorem ExtractShare.expUses_eq {c : Chan} {locked : Bool} {p : Process}
    {E : LinearCtx} {S : PureShareCtx} {act : Process}
    (h : ExtractShare c locked p E S act) :
    LinearCtx.expUses E + PureShareCtx.expUses S + act.expUses = p.expUses := by
  induction h with
  | base hex =>
    have := hex.expUses_eq
    simp only [PureShareCtx.expUses]; omega
  | shareSameL _ _ ih | shareSameR _ _ ih =>
    simp [PureShareCtx.expUses] at ih ⊢; omega
  | parL _ _ ih | parR _ _ ih | cutL _ _ _ ih | cutR _ _ _ ih
  | shareOtherL _ _ _ ih | shareOtherR _ _ _ ih | shareExpL _ _ _ ih | shareExpR _ _ _ ih =>
    simp [LinearCtx.expUses, CtxFrame.expUses] at ih ⊢; omega
  | cutL_swap _ _ _ _ _ _ ih | cutR_swap _ _ _ _ _ _ ih =>
    simp [LinearCtx.expUses, CtxFrame.expUses] at ih ⊢; omega

/-- `ExtractShare` preserves `FirstOrderExp`. -/
theorem ExtractShare.firstOrderExp {c : Chan} {locked : Bool} {p : Process}
    {E : LinearCtx} {S : PureShareCtx} {act : Process}
    (h : ExtractShare c locked p E S act) (hfo : p.FirstOrderExp) :
    LinearCtx.FirstOrderExp E ∧ PureShareCtx.FirstOrderExp S ∧ act.FirstOrderExp := by
  induction h with
  | base hex =>
    have ⟨hE, ha⟩ := hex.firstOrderExp hfo; exact ⟨hE, trivial, ha⟩
  | shareSameL _ _ ih =>
    have ⟨hE, hS, ha⟩ := ih hfo.1; exact ⟨hE, ⟨hfo.2, hS⟩, ha⟩
  | shareSameR _ _ ih =>
    have ⟨hE, hS, ha⟩ := ih hfo.2; exact ⟨hE, ⟨hfo.1, hS⟩, ha⟩
  | parL _ _ ih | cutL _ _ _ ih | shareOtherL _ _ _ ih | shareExpL _ _ _ ih =>
    have ⟨hE, hS, ha⟩ := ih hfo.1; exact ⟨⟨hfo.2, hE⟩, hS, ha⟩
  | parR _ _ ih | cutR _ _ _ ih | shareOtherR _ _ _ ih | shareExpR _ _ _ ih =>
    have ⟨hE, hS, ha⟩ := ih hfo.2; exact ⟨⟨hfo.1, hE⟩, hS, ha⟩
  | cutL_swap _ _ _ _ _ _ ih =>
    have ⟨hE, hS, ha⟩ := ih (hfo.1.perm _); exact ⟨⟨hfo.2.perm _, hE⟩, hS, ha⟩
  | cutR_swap _ _ _ _ _ _ ih =>
    have ⟨hE, hS, ha⟩ := ih (hfo.2.perm _); exact ⟨⟨hfo.1.perm _, hE⟩, hS, ha⟩

/-- **Shared-Cell Context Decomposition**:
Decomposes a well-typed `ExtractShare c locked p E S act` into `LinearCtxTyping (Γ_h + Δ_s) Γ E`,
`PureShareCtxTyping c a Δ_s S`, and `Typing ((c, usage/usageL a.dual) ::ₘ Γ_h) act`. -/
theorem ExtractShare.typing_split {c : Chan} {a : SessTy} {locked : Bool} {Γ : LCtx} {p : Process}
    {E : LinearCtx} {S : PureShareCtx} {act : Process}
    (hex : ExtractShare c locked p E S act)
    (htyp : Typing ((c, if locked then .usageL a.dual else .usage a.dual) ::ₘ Γ) p)
    (hcΓ : c ∉ Γ.chans) :
    ∃ Γ_h Δ_s,
      LinearCtxTyping (Γ_h + Δ_s) Γ E ∧
      PureShareCtxTyping c a Δ_s S ∧
      Typing ((c, if locked then .usageL a.dual else .usage a.dual) ::ₘ Γ_h) act ∧
      c ∉ Γ_h.chans ∧ LCtx.Disjoint Γ_h Δ_s := by
  induction hex generalizing Γ with
  | base hexL =>
    obtain ⟨Γ_h, hE, hact, hch⟩ := hexL.typing_split htyp hcΓ
    exact ⟨Γ_h, 0, by simpa using hE, .nil, hact, hch, LCtx.disjoint_zero_right _⟩
  | @shareSameL p₀ q₀ E₀ S₀ act₀ _ hsp ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases locked with
    | false =>
      cases htyp with
      | @shareBoth Γ₁ Γ₂ _ a' _ _ _ hp hq hc₁ hc₂ hdisj =>
        have hc_add : c ∉ (Γ₁ + Γ₂).chans := by
          rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hc₁ hc₂
        obtain ⟨hty, rfl⟩ := lctx_cons_cancel hΔ hc_add
        simp only [Bool.false_eq_true, ↓reduceIte] at hty
        injection hty with hdual
        have haeq : a' = a := SessTy.dual_injective hdual.symm
        subst haeq
        obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdisj_hs⟩ := ih hp hc₁
        have hE' := hE.add_ctx hdisj.symm
          (fun y hy hm ↦ hsp y hy (hq.mem_freeChans y (by simp [hm])))
        have hdisj_h2 : LCtx.Disjoint Γ_h Γ₂ := LCtx.Disjoint.mk (fun z hz h2 ↦ by
          rcases hE.mem_hole_chans z (by simp [hz]) with hm₁ | hysp
          · exact hdisj.not_mem_right hm₁ h2
          · exact hsp z hysp (hq.mem_freeChans z (by simp [h2])))
        have hdisj_s2 : LCtx.Disjoint Δ_s Γ₂ := LCtx.Disjoint.mk (fun z hz h2 ↦ by
          rcases hE.mem_hole_chans z (by simp [hz]) with hm₁ | hysp
          · exact hdisj.not_mem_right hm₁ h2
          · exact hsp z hysp (hq.mem_freeChans z (by simp [h2])))
        have hcomm1 : Γ₂ + (Γ_h + Δ_s) = Γ_h + (Δ_s + Γ₂) := by ac_rfl
        have hcomm2 : Γ₂ + Γ₁ = Γ₁ + Γ₂ := by ac_rfl
        rw [hcomm1, hcomm2] at hE'
        exact ⟨Γ_h, Δ_s + Γ₂, hE', .consLeft hS hq hc₂ hdisj_s2, hact, hch,
          LCtx.disjoint_add_right.mpr ⟨hdisj_hs, hdisj_h2⟩⟩
    | true =>
      cases htyp with
      | @shareLeft Γ₁ Γ₂ _ a' _ _ _ hp hq hc₁ hc₂ hdisj =>
        have hc_add : c ∉ (Γ₁ + Γ₂).chans := by
          rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hc₁ hc₂
        obtain ⟨hty, rfl⟩ := lctx_cons_cancel hΔ hc_add
        simp only [↓reduceIte] at hty
        injection hty with hdual
        have haeq : a' = a := SessTy.dual_injective hdual.symm
        subst haeq
        obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdisj_hs⟩ := ih hp hc₁
        have hE' := hE.add_ctx hdisj.symm
          (fun y hy hm ↦ hsp y hy (hq.mem_freeChans y (by simp [hm])))
        have hdisj_h2 : LCtx.Disjoint Γ_h Γ₂ := LCtx.Disjoint.mk (fun z hz h2 ↦ by
          rcases hE.mem_hole_chans z (by simp [hz]) with hm₁ | hysp
          · exact hdisj.not_mem_right hm₁ h2
          · exact hsp z hysp (hq.mem_freeChans z (by simp [h2])))
        have hdisj_s2 : LCtx.Disjoint Δ_s Γ₂ := LCtx.Disjoint.mk (fun z hz h2 ↦ by
          rcases hE.mem_hole_chans z (by simp [hz]) with hm₁ | hysp
          · exact hdisj.not_mem_right hm₁ h2
          · exact hsp z hysp (hq.mem_freeChans z (by simp [h2])))
        have hcomm1 : Γ₂ + (Γ_h + Δ_s) = Γ_h + (Δ_s + Γ₂) := by ac_rfl
        have hcomm2 : Γ₂ + Γ₁ = Γ₁ + Γ₂ := by ac_rfl
        rw [hcomm1, hcomm2] at hE'
        exact ⟨Γ_h, Δ_s + Γ₂, hE', .consLeft hS hq hc₂ hdisj_s2, hact, hch,
          LCtx.disjoint_add_right.mpr ⟨hdisj_hs, hdisj_h2⟩⟩
  | @shareSameR p₀ q₀ E₀ S₀ act₀ _ hsp ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases locked with
    | false =>
      cases htyp with
      | @shareBoth Γ₁ Γ₂ _ a' _ _ _ hp hq hc₁ hc₂ hdisj =>
        have hc_add : c ∉ (Γ₁ + Γ₂).chans := by
          rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hc₁ hc₂
        obtain ⟨hty, rfl⟩ := lctx_cons_cancel hΔ hc_add
        simp only [Bool.false_eq_true, ↓reduceIte] at hty
        injection hty with hdual
        have haeq : a' = a := SessTy.dual_injective hdual.symm
        subst haeq
        obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdisj_hs⟩ := ih hq hc₂
        have hE' := hE.add_ctx hdisj
          (fun y hy hm ↦ hsp y hy (hp.mem_freeChans y (by simp [hm])))
        have hdisj_h1 : LCtx.Disjoint Γ_h Γ₁ := LCtx.Disjoint.mk (fun z hz h1 ↦ by
          rcases hE.mem_hole_chans z (by simp [hz]) with hm₂ | hysp
          · exact hdisj.not_mem_right h1 hm₂
          · exact hsp z hysp (hp.mem_freeChans z (by simp [h1])))
        have hdisj_1s : LCtx.Disjoint Γ₁ Δ_s := LCtx.Disjoint.mk (fun z h1 hz ↦ by
          rcases hE.mem_hole_chans z (by simp [hz]) with hm₂ | hysp
          · exact hdisj.not_mem_right h1 hm₂
          · exact hsp z hysp (hp.mem_freeChans z (by simp [h1])))
        have hcomm1 : Γ₁ + (Γ_h + Δ_s) = Γ_h + (Γ₁ + Δ_s) := by ac_rfl
        rw [hcomm1] at hE'
        exact ⟨Γ_h, Γ₁ + Δ_s, hE', .consRight hS hp hc₁ hdisj_1s, hact, hch,
          LCtx.disjoint_add_right.mpr ⟨hdisj_h1, hdisj_hs⟩⟩
    | true =>
      cases htyp with
      | @shareRight Γ₁ Γ₂ _ a' _ _ _ hp hq hc₁ hc₂ hdisj =>
        have hc_add : c ∉ (Γ₁ + Γ₂).chans := by
          rw [LCtx.chans_add, Multiset.mem_add]; exact fun h ↦ h.elim hc₁ hc₂
        obtain ⟨hty, rfl⟩ := lctx_cons_cancel hΔ hc_add
        simp only [↓reduceIte] at hty
        injection hty with hdual
        have haeq : a' = a := SessTy.dual_injective hdual.symm
        subst haeq
        obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdisj_hs⟩ := ih hq hc₂
        have hE' := hE.add_ctx hdisj
          (fun y hy hm ↦ hsp y hy (hp.mem_freeChans y (by simp [hm])))
        have hdisj_h1 : LCtx.Disjoint Γ_h Γ₁ := LCtx.Disjoint.mk (fun z hz h1 ↦ by
          rcases hE.mem_hole_chans z (by simp [hz]) with hm₂ | hysp
          · exact hdisj.not_mem_right h1 hm₂
          · exact hsp z hysp (hp.mem_freeChans z (by simp [h1])))
        have hdisj_1s : LCtx.Disjoint Γ₁ Δ_s := LCtx.Disjoint.mk (fun z h1 hz ↦ by
          rcases hE.mem_hole_chans z (by simp [hz]) with hm₂ | hysp
          · exact hdisj.not_mem_right h1 hm₂
          · exact hsp z hysp (hp.mem_freeChans z (by simp [h1])))
        have hcomm1 : Γ₁ + (Γ_h + Δ_s) = Γ_h + (Γ₁ + Δ_s) := by ac_rfl
        rw [hcomm1] at hE'
        exact ⟨Γ_h, Γ₁ + Δ_s, hE', .consRight hS hp hc₁ hdisj_1s, hact, hch,
          LCtx.disjoint_add_right.mpr ⟨hdisj_h1, hdisj_hs⟩⟩
  | parL hcq _ ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @par Γ₁ Γ₂ _ _ hp hq hdisj =>
      have hc₂ : (c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ∉ Γ₂ :=
        fun hm ↦ hcq (hq.mem_freeChans c (mem_chans_of_mem hm))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_add_left hΔ hc₂
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hp (fun hm ↦ hcΓ (by simp [hm]))
      exact ⟨Γ_h, Δ_s, .cons hE (.parL hq (LCtx.Disjoint.mk
        (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hS, hact, hch, hdh⟩
  | parR hcp _ ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @par Γ₁ Γ₂ _ _ hp hq hdisj =>
      have hc₁ : (c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ∉ Γ₁ :=
        fun hm ↦ hcp (hp.mem_freeChans c (mem_chans_of_mem hm))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_add_right hΔ hc₁
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hq (fun hm ↦ hcΓ (by simp [hm]))
      exact ⟨Γ_h, Δ_s, .cons hE (.parR hp (LCtx.Disjoint.mk
        (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))), hS, hact, hch, hdh⟩
  | @cutL y b _ _ _ _ _ hne hcq _ ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hc₂ : (c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ∉ Γ₂ :=
        fun hm ↦ hcq (hq.mem_freeChans c (by simp [mem_chans_of_mem hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_add_left hΔ hc₂
      have hc₁' : c ∉ LCtx.chans ((y, b) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcy ↦ hne hcy.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hp
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hp hc₁'
      exact ⟨Γ_h, Δ_s, .cons hE (.cutL hq (fun hm ↦ hy₁ (by simp [hm])) hy₂
        (LCtx.Disjoint.mk (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hS, hact, hch, hdh⟩
  | @cutL_swap y w b p₀ q₀ E₀ S₀ act₀ hyc hwc hcq hwp hwq _ ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hc₂ : (c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ∉ Γ₂ :=
        fun hm ↦ hcq (hq.mem_freeChans c (by simp [mem_chans_of_mem hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_add_left hΔ hc₂
      have hw₁ : w ∉ LCtx.chans
          ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ₁') :=
        fun hm ↦ hwp (hp.mem_freeChans w (by
          simp only [LCtx.chans_cons, Multiset.mem_cons] at hm ⊢; exact Or.inr hm))
      have hw₁' : w ∉ LCtx.chans Γ₁' := fun hm ↦ hw₁ (by simp [hm])
      have hw₂ : w ∉ LCtx.chans Γ₂ := fun hm ↦ hwq (hq.mem_freeChans w (by simp [hm]))
      have hp' := hp.perm (Equiv.swap y w)
      rw [LCtx.mapChans_cons, Equiv.swap_apply_left, LCtx.mapChans_swap_of_not_mem hy₁ hw₁,
          Multiset.cons_swap] at hp'
      have hq' := hq.perm (Equiv.swap y w)
      rw [LCtx.mapChans_cons, Equiv.swap_apply_left, LCtx.mapChans_swap_of_not_mem hy₂ hw₂] at hq'
      have hc₁' : c ∉ LCtx.chans ((w, b) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcw ↦ hwc hcw.symm) (fun hm ↦ hcΓ (by simp [hm]))
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hp' hc₁'
      exact ⟨Γ_h, Δ_s, .cons hE (.cutL hq' hw₁' hw₂
        (LCtx.Disjoint.mk (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hS, hact, hch, hdh⟩
  | @cutR y b _ _ _ _ _ hne hcp _ ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hc₁ : (c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ∉ Γ₁ :=
        fun hm ↦ hcp (hp.mem_freeChans c (by simp [mem_chans_of_mem hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_add_right hΔ hc₁
      have hc₂' : c ∉ LCtx.chans ((y, b.dual) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcy ↦ hne hcy.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hq
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hq hc₂'
      exact ⟨Γ_h, Δ_s, .cons hE (.cutR hp hy₁ (fun hm ↦ hy₂ (by simp [hm]))
        (LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))),
        hS, hact, hch, hdh⟩
  | @cutR_swap y w b p₀ q₀ E₀ S₀ act₀ hyc hwc hcp hwp hwq _ ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @cut Γ₁ Γ₂ _ _ _ _ hp hq hy₁ hy₂ hdisj =>
      have hc₁ : (c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ∉ Γ₁ :=
        fun hm ↦ hcp (hp.mem_freeChans c (by simp [mem_chans_of_mem hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_add_right hΔ hc₁
      have hw₁ : w ∉ LCtx.chans Γ₁ := fun hm ↦ hwp (hp.mem_freeChans w (by simp [hm]))
      have hw₂ : w ∉ LCtx.chans
          ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ₂') :=
        fun hm ↦ hwq (hq.mem_freeChans w (by
          simp only [LCtx.chans_cons, Multiset.mem_cons] at hm ⊢; exact Or.inr hm))
      have hw₂' : w ∉ LCtx.chans Γ₂' := fun hm ↦ hw₂ (by simp [hm])
      have hp' := hp.perm (Equiv.swap y w)
      rw [LCtx.mapChans_cons, Equiv.swap_apply_left, LCtx.mapChans_swap_of_not_mem hy₁ hw₁] at hp'
      have hq' := hq.perm (Equiv.swap y w)
      rw [LCtx.mapChans_cons, Equiv.swap_apply_left, LCtx.mapChans_swap_of_not_mem hy₂ hw₂,
          Multiset.cons_swap] at hq'
      have hc₂' : c ∉ LCtx.chans ((w, b.dual) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcw ↦ hwc hcw.symm) (fun hm ↦ hcΓ (by simp [hm]))
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hq' hc₂'
      exact ⟨Γ_h, Δ_s, .cons hE (.cutR hp' hw₁ hw₂'
        (LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))),
        hS, hact, hch, hdh⟩
  | @shareOtherL _ d _ _ _ _ _ hne hcq _ ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareBoth Γ₁ Γ₂ _ b _ _ hdisp hp hq hd₁ hd₂ hdisj =>
      have hc₂ : c ∉ LCtx.chans Γ₂ := fun hm ↦ hcq (hq.mem_freeChans c (by simp [hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_cons_add_left hΔ hne hc₂
      have hc₁' : c ∉ LCtx.chans ((d, b.dual.usage) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcd ↦ hne hcd.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hp
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hp hc₁'
      exact ⟨Γ_h, Δ_s, .cons hE (.shareBothL hdisp hq (fun hm ↦ hd₁ (by simp [hm])) hd₂
        (LCtx.Disjoint.mk (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hS, hact, hch, hdh⟩
    | @shareLeft Γ₁ Γ₂ _ b _ _ hdisp hp hq hd₁ hd₂ hdisj =>
      have hc₂ : c ∉ LCtx.chans Γ₂ := fun hm ↦ hcq (hq.mem_freeChans c (by simp [hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_cons_add_left hΔ hne hc₂
      have hc₁' : c ∉ LCtx.chans ((d, b.dual.usageL) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcd ↦ hne hcd.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hp
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hp hc₁'
      exact ⟨Γ_h, Δ_s, .cons hE (.shareLeftL hdisp hq (fun hm ↦ hd₁ (by simp [hm])) hd₂
        (LCtx.Disjoint.mk (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hS, hact, hch, hdh⟩
    | @shareRight Γ₁ Γ₂ _ b _ _ hdisp hp hq hd₁ hd₂ hdisj =>
      have hc₂ : c ∉ LCtx.chans Γ₂ := fun hm ↦ hcq (hq.mem_freeChans c (by simp [hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_cons_add_left hΔ hne hc₂
      have hc₁' : c ∉ LCtx.chans ((d, b.dual.usage) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcd ↦ hne hcd.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hp
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hp hc₁'
      exact ⟨Γ_h, Δ_s, .cons hE (.shareRightL hdisp hq (fun hm ↦ hd₁ (by simp [hm])) hd₂
        (LCtx.Disjoint.mk (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hS, hact, hch, hdh⟩
  | @shareOtherR _ d _ _ _ _ _ hne hcp _ ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareBoth Γ₁ Γ₂ _ b _ _ hdisp hp hq hd₁ hd₂ hdisj =>
      have hc₁ : c ∉ LCtx.chans Γ₁ := fun hm ↦ hcp (hp.mem_freeChans c (by simp [hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_cons_add_right hΔ hne hc₁
      have hc₂' : c ∉ LCtx.chans ((d, b.dual.usage) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcd ↦ hne hcd.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hq
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hq hc₂'
      exact ⟨Γ_h, Δ_s, .cons hE (.shareBothR hdisp hp hd₁ (fun hm ↦ hd₂ (by simp [hm]))
        (LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))),
        hS, hact, hch, hdh⟩
    | @shareLeft Γ₁ Γ₂ _ b _ _ hdisp hp hq hd₁ hd₂ hdisj =>
      have hc₁ : c ∉ LCtx.chans Γ₁ := fun hm ↦ hcp (hp.mem_freeChans c (by simp [hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_cons_add_right hΔ hne hc₁
      have hc₂' : c ∉ LCtx.chans ((d, b.dual.usage) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcd ↦ hne hcd.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hq
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hq hc₂'
      exact ⟨Γ_h, Δ_s, .cons hE (.shareLeftR hdisp hp hd₁ (fun hm ↦ hd₂ (by simp [hm]))
        (LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))),
        hS, hact, hch, hdh⟩
    | @shareRight Γ₁ Γ₂ _ b _ _ hdisp hp hq hd₁ hd₂ hdisj =>
      have hc₁ : c ∉ LCtx.chans Γ₁ := fun hm ↦ hcp (hp.mem_freeChans c (by simp [hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_cons_add_right hΔ hne hc₁
      have hc₂' : c ∉ LCtx.chans ((d, b.dual.usageL) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcd ↦ hne hcd.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hq
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hq hc₂'
      exact ⟨Γ_h, Δ_s, .cons hE (.shareRightR hdisp hp hd₁ (fun hm ↦ hd₂ (by simp [hm]))
        (LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))),
        hS, hact, hch, hdh⟩
  | @shareExpL d _ _ _ _ _ hne hcq _ ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareExp Γ₁ Γ₂ _ b _ _ hp hq hd₁ hd₂ hdisj =>
      have hc₂ : c ∉ LCtx.chans Γ₂ := fun hm ↦ hcq (hq.mem_freeChans c (by simp [hm]))
      obtain ⟨Γ₁', rfl, rfl⟩ := multiset_cons_eq_cons_add_left hΔ hne hc₂
      have hc₁' : c ∉ LCtx.chans ((d, b.quest) ::ₘ Γ₁') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcd ↦ hne hcd.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hp
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hp hc₁'
      exact ⟨Γ_h, Δ_s, .cons hE (.shareExpL hq (fun hm ↦ hd₁ (by simp [hm])) hd₂
        (LCtx.Disjoint.mk (fun z hz ↦ hdisj.not_mem_right (by simp [hz])))), hS, hact, hch, hdh⟩
  | @shareExpR d _ _ _ _ _ hne hcp _ ih =>
    generalize hΔ :
      ((c, if locked then SessTy.usageL a.dual else SessTy.usage a.dual) ::ₘ Γ : LCtx) = Δ at htyp
    cases htyp with
    | @shareExp Γ₁ Γ₂ _ b _ _ hp hq hd₁ hd₂ hdisj =>
      have hc₁ : c ∉ LCtx.chans Γ₁ := fun hm ↦ hcp (hp.mem_freeChans c (by simp [hm]))
      obtain ⟨Γ₂', rfl, rfl⟩ := multiset_cons_eq_cons_add_right hΔ hne hc₁
      have hc₂' : c ∉ LCtx.chans ((d, b.quest) ::ₘ Γ₂') := by
        rw [LCtx.chans_cons, Multiset.mem_cons]
        exact fun h ↦ h.elim (fun hcd ↦ hne hcd.symm) (fun hm ↦ hcΓ (by simp [hm]))
      rw [Multiset.cons_swap] at hq
      obtain ⟨Γ_h, Δ_s, hE, hS, hact, hch, hdh⟩ := ih hq hc₂'
      exact ⟨Γ_h, Δ_s, .cons hE (.shareExpR hp hd₁ (fun hm ↦ hd₂ (by simp [hm]))
        (LCtx.Disjoint.mk (fun z hz hm ↦ hdisj.not_mem_right hz (by simp [hm])))),
        hS, hact, hch, hdh⟩

end Papers.arxiv_2505_20848
