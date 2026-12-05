module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, Tiago M. L. de Veras, Ruy
   J. G. B. de Queiroz, Anjolina G. de Oliveira, "Computational Paths Form a Weak ω-Groupoid",
   arXiv:2512.00657, https://arxiv.org/abs/2512.00657. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00657.Rewriting

/-!
# The Cell Tower and Canonicity for Computational Paths

Definitions and properties of the infinite tower of `n`-cells (`arXiv:2512.00657`, Section 3
and Section 6.1):

## Main definitions

* `Papers.arxiv_2512_00657.Cell0` and `Papers.arxiv_2512_00657.Cell1`: 0-cells (points of
  `A`) and bundled 1-cells `(a, b, p)` (`main.tex:367-386`).
* `Papers.arxiv_2512_00657.Cell2`: Data-level 2-cells (derivations between parallel paths
  built from `refl`, `step`, `inv`, and `comp`) (`main.tex:390-410`, Definition `def:2cell`),
  together with whiskering, horizontal composition, associator, unitors, inverse witnesses,
  `normalizingDeriv` (`δ_p`), and `canonicalDeriv` (`γ_{p,q}`) (`main.tex:561-590`).
* `Papers.arxiv_2512_00657.MetaStep3` and `Papers.arxiv_2512_00657.Cell3`: Primitive 3-cell
  meta-steps (groupoid laws, `step_eq`, canonicity `can`, pentagon, triangle, interchange, and
  whiskering) and 3-cells (`main.tex:453-503, 592-605`).
* `Papers.arxiv_2512_00657.Deriv`, `Papers.arxiv_2512_00657.HigherMetaStep`,
  `Papers.arxiv_2512_00657.Cell4`, `Papers.arxiv_2512_00657.HigherLevel`, and
  `Papers.arxiv_2512_00657.Cell`: Uniform infinite cell tower `Cell n A` for all `n : ℕ`
  (`main.tex:507-532`).

## Main results

* `Papers.arxiv_2512_00657.rwEq_iff_nonempty_cell2`: `p ~ q ↔ Nonempty (Cell2 p q)`
  (`main.tex:418-425`, Lemma `lem:rweq-cell2`).
* `Papers.arxiv_2512_00657.nf_eq_of_cell2`: Any 2-cell `d : Cell2 p q` implies `‖p‖ = ‖q‖`
  (`main.tex:543-546`, Lemma `lem:nf-equiv`).
* `Papers.arxiv_2512_00657.canonicalCell3` and `loopContract`: Derived 3-cell contractibility
  `χ_3(d₁, d₂) := can d₁ ∘ inv (can d₂)` and loop contraction (`main.tex:635-666`).
* `Papers.arxiv_2512_00657.cell2_nontrivial`, `cell3_nontrivial`, and
  `exists_parallel_isEmpty_cell2`: Witnesses confirming non-truncation (cells live in `Type u`
  as genuine data) and non-indiscreteness (`main.tex:412-416, 554-559, 1117-1125`).
-/

namespace Papers.arxiv_2512_00657

public section

universe u

/-! ### Section 3.1–3.2: Dimension 0 (Points) and Dimension 1 (Paths) -/

/-- 0-cells on a type `A`: simply the elements of `A` (`main.tex:367-372`, Definition: 0-cells). -/
abbrev Cell0 (A : Type u) : Type u := A

/-- Bundled 1-cells on `A`: triples `(a, b, p)` where `p : Path a b` (`main.tex:376-386`,
Definition: 1-cells). -/
@[ext]
structure Cell1 (A : Type u) : Type u where
  /-- Source 0-cell of the path. -/
  src : A
  /-- Target 0-cell of the path. -/
  tgt : A
  /-- Underlying computational path from `src` to `tgt`. -/
  path : Path src tgt

/-- Bundled pair of parallel 1-cells `(a, b, p, q)` indexing the fibre of 2-cells `Cell2 p q`. -/
@[ext]
structure ParallelPaths (A : Type u) : Type u where
  /-- Common source 0-cell. -/
  ptSrc : A
  /-- Common target 0-cell. -/
  ptTgt : A
  /-- Source 1-cell path. -/
  srcPath : Path ptSrc ptTgt
  /-- Target 1-cell path. -/
  tgtPath : Path ptSrc ptTgt

/-! ### Section 3.3: Dimension 2 (Derivations Between Paths) -/

/-- Fibrewise 2-cells `Cell2 p q` (`main.tex:390-410`, Definition `def:2cell`): data-level
derivations between parallel paths `p, q : Path a b` in `Type u`. -/
inductive Cell2 {A : Type u} {a b : A} : Path a b → Path a b → Type u where
  /-- Identity 2-cell `ρ(p) : Cell2 p p` (`main.tex:398`). -/
  | refl (p : Path a b) : Cell2 p p
  /-- Single rewrite step `step(s) : Cell2 p q` (`main.tex:399`). -/
  | step {p q : Path a b} (s : Step p q) : Cell2 p q
  /-- Inverse 2-cell `inv(d) : Cell2 q p` (`main.tex:400`). -/
  | inv {p q : Path a b} (d : Cell2 p q) : Cell2 q p
  /-- Vertical composition `d₁ ∘ d₂ : Cell2 p r` (`main.tex:401`). -/
  | comp {p q r : Path a b} (d₁ : Cell2 p q) (d₂ : Cell2 q r) : Cell2 p r

namespace Cell2

/-- Forgetful projection from a 2-cell derivation to propositional rewrite equivalence `RwEq`
(`main.tex:436-442`, Lemma `lem:rweq-cell2`, `(2 ⇒ 1)`). -/
theorem toRwEq {A : Type u} {a b : A} {p q : Path a b} (d : Cell2 p q) : RwEq p q := by
  induction d with
  | refl p => exact rwEq_refl p
  | step s => exact rwEq_of_step s
  | inv _ ih => exact rwEq_symm ih
  | comp _ _ ih₁ ih₂ => exact rwEq_trans ih₁ ih₂

/-- Associator 2-cell `α_{p,q,r} : τ(τ(p, q), r) → τ(p, τ(q, r))` via `▷_{tt}`
(`main.tex:869`, Theorem `thm:assoc`). -/
@[expose]
def assoc {A : Type u} {a b c d : A} (p : Path a b) (q : Path b c) (r : Path c d) :
    Cell2 (.trans (.trans p q) r) (.trans p (.trans q r)) :=
  .step (.trans_assoc p q r)

/-- Left unitor 2-cell `λ_p : τ(ρ_a, p) → p` via `▷_{tlr}` (`main.tex:903`,
Theorem `thm:left-unit`). -/
@[expose]
def lunit {A : Type u} {a b : A} (p : Path a b) : Cell2 (.trans (.refl a) p) p :=
  .step (.trans_refl_left p)

/-- Right unitor 2-cell `ϱ_p : τ(p, ρ_b) → p` via `▷_{trr}` (`main.tex:929`,
Theorem `thm:right-unit`). -/
@[expose]
def runit {A : Type u} {a b : A} (p : Path a b) : Cell2 (.trans p (.refl b)) p :=
  .step (.trans_refl_right p)

/-- Left inverse 2-cell `ι_{L,p} : τ(σ(p), p) → ρ_b` via `▷_{tsr}` (`main.tex:957`,
Theorem `thm:left-inv`). -/
@[expose]
def linv {A : Type u} {a b : A} (p : Path a b) : Cell2 (.trans (.symm p) p) (.refl b) :=
  .step (.symm_trans p)

/-- Right inverse 2-cell `ι_{R,p} : τ(p, σ(p)) → ρ_a` via `▷_{tr}` (`main.tex:977`,
Theorem `thm:right-inv`). -/
@[expose]
def rinv {A : Type u} {a b : A} (p : Path a b) : Cell2 (.trans p (.symm p)) (.refl a) :=
  .step (.trans_symm p)

/-- Double symmetry 2-cell `σ(σ(p)) → p` via `▷_{ss}` (`main.tex:984-993`,
Theorem: Double Symmetry). -/
@[expose]
def doubleSymm {A : Type u} {a b : A} (p : Path a b) : Cell2 (.symm (.symm p)) p :=
  .step (.symm_symm p)

/-- Right whiskering of a 2-cell `α : Cell2 f f'` by a 1-cell `g : Path b c`
(`main.tex:1025-1033`, Definition `def:whiskering`). -/
@[expose]
def whiskerRight {A : Type u} {a b c : A} {f f' : Path a b} (α : Cell2 f f') (g : Path b c) :
    Cell2 (.trans f g) (.trans f' g) :=
  match α with
  | .refl p => .refl (.trans p g)
  | .step s => .step (.trans_congr_left g s)
  | .inv d => .inv (d.whiskerRight g)
  | .comp d₁ d₂ => .comp (d₁.whiskerRight g) (d₂.whiskerRight g)

/-- Left whiskering of a 2-cell `α : Cell2 f f'` by a 1-cell `h : Path z a`
(`main.tex:1025-1033`, Definition `def:whiskering`). -/
@[expose]
def whiskerLeft {A : Type u} {z a b : A} (h : Path z a) {f f' : Path a b} (α : Cell2 f f') :
    Cell2 (.trans h f) (.trans h f') :=
  match α with
  | .refl p => .refl (.trans h p)
  | .step s => .step (.trans_congr_right h s)
  | .inv d => .inv (d.whiskerLeft h)
  | .comp d₁ d₂ => .comp (d₁.whiskerLeft h) (d₂.whiskerLeft h)

/-- Horizontal composition `α ⋆_h β := whiskerRight(α, g) ∘ whiskerLeft(f', β)`
(`main.tex:1006-1023`, Definition `def:hcomp`). -/
@[expose]
def hcomp {A : Type u} {a b c : A} {f f' : Path a b} {g g' : Path b c}
    (α : Cell2 f f') (β : Cell2 g g') : Cell2 (.trans f g) (.trans f' g') :=
  .comp (α.whiskerRight g) (β.whiskerLeft f')

/-- Alternative horizontal composition `whiskerLeft(f, β) ∘ whiskerRight(α, g')`
(`main.tex:1020`, Definition `def:hcomp`). -/
@[expose]
def hcompAlt {A : Type u} {a b c : A} {f f' : Path a b} {g g' : Path b c}
    (α : Cell2 f f') (β : Cell2 g g') : Cell2 (.trans f g) (.trans f' g') :=
  .comp (β.whiskerLeft f) (α.whiskerRight g')

/-- Left path of the pentagon diagram (`main.tex:1056`, Theorem `thm:pentagon`). -/
@[expose]
def pentagonLeft {A : Type u} {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Cell2 (.trans (.trans (.trans f g) h) k) (.trans f (.trans g (.trans h k))) :=
  .comp (assoc (.trans f g) h k) (assoc f g (.trans h k))

/-- Right path of the pentagon diagram (`main.tex:1057`, Theorem `thm:pentagon`). -/
@[expose]
def pentagonRight {A : Type u} {a b c d e : A}
    (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
    Cell2 (.trans (.trans (.trans f g) h) k) (.trans f (.trans g (.trans h k))) :=
  .comp (.comp ((assoc f g h).whiskerRight k) (assoc f (.trans g h) k))
    ((assoc g h k).whiskerLeft f)

/-- Left path of the triangle diagram (`main.tex:1081`, Theorem `thm:triangle`). -/
@[expose]
def triangleLeft {A : Type u} {a b c : A} (f : Path a b) (g : Path b c) :
    Cell2 (.trans (.trans f (.refl b)) g) (.trans f g) :=
  .comp (assoc f (.refl b) g) ((lunit g).whiskerLeft f)

/-- Right path of the triangle diagram (`main.tex:1082`, Theorem `thm:triangle`). -/
@[expose]
def triangleRight {A : Type u} {a b c : A} (f : Path a b) (g : Path b c) :
    Cell2 (.trans (.trans f (.refl b)) g) (.trans f g) :=
  (runit f).whiskerRight g

/-- Left side of the interchange law (`main.tex:1102`, Theorem `thm:interchange`). -/
@[expose]
def interchangeLeft {A : Type u} {a b c : A} {f f' : Path a b} {g g' : Path b c}
    (α : Cell2 f f') (β : Cell2 g g') : Cell2 (.trans f g) (.trans f' g') :=
  hcomp α β

/-- Right side of the interchange law (`main.tex:1102`, Theorem `thm:interchange`). -/
@[expose]
def interchangeRight {A : Type u} {a b c : A} {f f' : Path a b} {g g' : Path b c}
    (α : Cell2 f f') (β : Cell2 g g') : Cell2 (.trans f g) (.trans f' g') :=
  hcompAlt α β

/-- Lift a 2-cell derivation along a function `f : A → B`. -/
@[expose]
def congrArg {A : Type u} {B : Type u} (f : A → B) {a b : A} {p q : Path a b}
    (d : Cell2 p q) : Cell2 (Path.congrArg f p) (Path.congrArg f q) :=
  match d with
  | .refl p => .refl (Path.congrArg f p)
  | .step s => .step (s.congrArg f)
  | .inv d => .inv (d.congrArg f)
  | .comp d₁ d₂ => .comp (d₁.congrArg f) (d₂.congrArg f)

end Cell2

/-- Equivalence of `RwEq` and `Cell2` inhabitedness (`main.tex:418-425`, Lemma `lem:rweq-cell2`):
`p ~ q ↔ Nonempty (Cell2 p q)`. -/
theorem rwEq_iff_nonempty_cell2 {A : Type u} {a b : A} {p q : Path a b} :
    RwEq p q ↔ Nonempty (Cell2 p q) := by
  constructor
  · intro h
    induction h with
    | rel _ _ s => exact ⟨.step s⟩
    | refl p => exact ⟨.refl p⟩
    | symm _ _ _ ih =>
      rcases ih with ⟨d⟩
      exact ⟨.inv d⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁⟩
      rcases ih₂ with ⟨d₂⟩
      exact ⟨.comp d₁ d₂⟩
  · rintro ⟨d⟩
    exact d.toRwEq

/-- If there exists a 2-cell `d : Cell2 p q`, then `p` and `q` share the same normal form
(`main.tex:543-546`, Lemma `lem:nf-equiv`). -/
theorem nf_eq_of_cell2 {A : Type u} {a b : A} {p q : Path a b} (d : Cell2 p q) :
    p.nf = q.nf :=
  nf_eq_of_rwEq d.toRwEq

/-! ### Section 3.5: Normalizing Derivation `δ_p` and Canonical Derivation `γ_{p,q}` -/

/-- Convert a forward rewrite chain `p = r_0 ⇝ r_1 ⇝ ... ⇝ r_k = q` into a 2-cell derivation
`step(s_1) ∘ ... ∘ step(s_k)` (with `refl(p)` when `k = 0`) (`main.tex:567-571`). -/
@[expose]
def RwChain.toCell2 {A : Type u} {a b : A} {p q : Path a b} : RwChain p q → Cell2 p q
  | .refl p => .refl p
  | .head s (.refl _) => .step s
  | .head s rest => .comp (.step s) rest.toCell2

/-- Normalizing derivation `δ_p : Cell2 p ‖p‖` constructed from the forward normalizing chain
(`main.tex:561-572`, Definition `def:normalizing-deriv`). -/
@[expose]
def normalizingDeriv {A : Type u} {a b : A} (p : Path a b) : Cell2 p p.nf :=
  (normalizingChain p).toCell2

private theorem toCell2_eqRec_refl {A : Type u} {a b : A} {p q : Path a b} (h : p = q) :
    (Eq.rec (motive := fun x _ ↦ RwChain p x) (RwChain.refl p) h).toCell2 =
      Eq.rec (motive := fun x _ ↦ Cell2 p x) (Cell2.refl p) h := by
  cases h
  rfl

/-- If `p` is already in normal form, `normalizingDeriv p` is `Cell2.refl p` (up to `p = ‖p‖`)
(`main.tex:571`, Definition `def:normalizing-deriv`). -/
theorem normalizingDeriv_eq_refl_of_normal {A : Type u} {a b : A} {p : Path a b}
    (hp : Relation.Normal (@Step A a b) p) :
    normalizingDeriv p =
      Eq.rec (motive := fun x _ ↦ Cell2 p x) (Cell2.refl p) (eq_nf_of_normal hp) := by
  unfold normalizingDeriv
  rw [normalizingChain_eq_refl_of_normal hp]
  exact toCell2_eqRec_refl (eq_nf_of_normal hp)

/-- Canonical derivation `γ_{p,q} := δ_p ∘ inv(δ_q) : Cell2 p q` for rewrite-equivalent paths
`p, q : Path a b` (`main.tex:574-590`, Definition `def:canonical`). Because `h : RwEq p q` lives
in `Prop`, `canonicalDeriv h` depends solely on `p` and `q`, not on which proof `h` is given. -/
@[expose]
def canonicalDeriv {A : Type u} {a b : A} {p q : Path a b} (h : RwEq p q) : Cell2 p q :=
  .comp (normalizingDeriv p) (.inv (nf_eq_of_rwEq h ▸ normalizingDeriv q))

/-! ### Section 3.4: Generic Derivation Tower, `MetaStep3`, `Cell3`, and Higher Cells -/

/-- Uniform free-groupoid derivation type `Deriv S x y` at higher dimensions (`n ≥ 3`):
built from `refl`, `step` (from a primitive meta-step type `S`), `inv`, and `comp`
(`main.tex:453-465, 519-532`). -/
inductive Deriv {X : Type u} (S : X → X → Type u) : X → X → Type u where
  /-- Identity derivation `ρ(x)`. -/
  | refl (x : X) : Deriv S x x
  /-- Single primitive meta-step `step(s)`. -/
  | step {x y : X} (s : S x y) : Deriv S x y
  /-- Inverse derivation `inv(α)`. -/
  | inv {x y : X} (α : Deriv S x y) : Deriv S y x
  /-- Vertical composition `α ∘ β`. -/
  | comp {x y z : X} (α : Deriv S x y) (β : Deriv S y z) : Deriv S x z

/-- Primitive 3-cell meta-steps `MetaStep3 d₁ d₂` (`main.tex:467-503, 592-605`, Definitions
`def:metastep3` and `def:canonicity`). Includes the 2-cell groupoid laws, `step_eq`, the
canonicity constructor `can`, the higher coherences (`pentagon`, `triangle`, `interchange`),
and vertical/horizontal whiskering operations. -/
inductive MetaStep3 {A : Type u} : {a b : A} → {p q : Path a b} → Cell2 p q → Cell2 p q → Type u
  where
  /-- Right unit law for vertical composition of 2-cells (`main.tex:473`). -/
  | vcomp_refl_right {a b : A} {p q : Path a b} (d : Cell2 p q) :
      MetaStep3 (.comp d (.refl q)) d
  /-- Left unit law for vertical composition of 2-cells (`main.tex:474`). -/
  | vcomp_refl_left {a b : A} {p q : Path a b} (d : Cell2 p q) :
      MetaStep3 (.comp (.refl p) d) d
  /-- Associativity of vertical composition of 2-cells (`main.tex:475`). -/
  | vcomp_assoc {a b : A} {p q r s : Path a b}
      (d₁ : Cell2 p q) (d₂ : Cell2 q r) (d₃ : Cell2 r s) :
      MetaStep3 (.comp (.comp d₁ d₂) d₃) (.comp d₁ (.comp d₂ d₃))
  /-- Involution of 2-cell inverse (`main.tex:476`). -/
  | inv_inv {a b : A} {p q : Path a b} (d : Cell2 p q) :
      MetaStep3 (.inv (.inv d)) d
  /-- Right inverse law for 2-cells (`main.tex:477`). -/
  | vcomp_inv_right {a b : A} {p q : Path a b} (d : Cell2 p q) :
      MetaStep3 (.comp d (.inv d)) (.refl p)
  /-- Left inverse law for 2-cells (`main.tex:478`). -/
  | vcomp_inv_left {a b : A} {p q : Path a b} (d : Cell2 p q) :
      MetaStep3 (.comp (.inv d) d) (.refl q)
  /-- Step coherence: any two propositional step witnesses yield connected 2-cells
  (`main.tex:483`). -/
  | step_eq {a b : A} {p q : Path a b} (s₁ s₂ : Step p q) :
      MetaStep3 (.step s₁) (.step s₂)
  /-- Canonicity constructor `can_d : MetaStep3 d γ_{p,q}` connecting every derivation `d` to
  the canonical derivation factoring through normal forms (`main.tex:488, 592-605`). -/
  | can {a b : A} {p q : Path a b} (d : Cell2 p q) :
      MetaStep3 d (canonicalDeriv d.toRwEq)
  /-- Pentagon coherence primitive 3-cell (`main.tex:493, 1064`). -/
  | pentagon {a b c d e : A}
      (f : Path a b) (g : Path b c) (h : Path c d) (k : Path d e) :
      MetaStep3 (Cell2.pentagonLeft f g h k) (Cell2.pentagonRight f g h k)
  /-- Triangle coherence primitive 3-cell (`main.tex:494, 1089`). -/
  | triangle {a b c : A} (f : Path a b) (g : Path b c) :
      MetaStep3 (Cell2.triangleLeft f g) (Cell2.triangleRight f g)
  /-- Interchange coherence primitive 3-cell (`main.tex:495, 1108`). -/
  | interchange {a b c : A} {f f' : Path a b} {g g' : Path b c}
      (α : Cell2 f f') (β : Cell2 g g') :
      MetaStep3 (Cell2.interchangeLeft α β) (Cell2.interchangeRight α β)
  /-- Vertical left whiskering of a 3-cell meta-step (`main.tex:500`). -/
  | whiskerLeft {a b : A} {p q r : Path a b} (d₀ : Cell2 p q) {d₁ d₂ : Cell2 q r}
      (m : MetaStep3 d₁ d₂) :
      MetaStep3 (.comp d₀ d₁) (.comp d₀ d₂)
  /-- Vertical right whiskering of a 3-cell meta-step (`main.tex:501`). -/
  | whiskerRight {a b : A} {p q r : Path a b} {d₁ d₂ : Cell2 p q}
      (m : MetaStep3 d₁ d₂) (d₃ : Cell2 q r) :
      MetaStep3 (.comp d₁ d₃) (.comp d₂ d₃)
  /-- Horizontal left whiskering of a 3-cell meta-step by a 1-cell (`main.tex:500`). -/
  | hwhiskerLeft {z a b : A} (h : Path z a) {p q : Path a b} {d₁ d₂ : Cell2 p q}
      (m : MetaStep3 d₁ d₂) :
      MetaStep3 (d₁.whiskerLeft h) (d₂.whiskerLeft h)
  /-- Horizontal right whiskering of a 3-cell meta-step by a 1-cell (`main.tex:501`). -/
  | hwhiskerRight {a b c : A} {p q : Path a b} {d₁ d₂ : Cell2 p q}
      (m : MetaStep3 d₁ d₂) (g : Path b c) :
      MetaStep3 (d₁.whiskerRight g) (d₂.whiskerRight g)
  /-- Congruence of 3-cell meta-steps under 2-cell inversion. -/
  | inv_congr {a b : A} {p q : Path a b} {d₁ d₂ : Cell2 p q}
      (m : MetaStep3 d₁ d₂) :
      MetaStep3 (.inv d₁) (.inv d₂)

/-- Fibrewise 3-cells `Cell3 d₁ d₂` (`main.tex:453-465`, Definition: 3-cells):
derivations built from `MetaStep3`. -/
abbrev Cell3 {A : Type u} {a b : A} {p q : Path a b}
    (d₁ d₂ : Cell2 p q) : Type u :=
  Deriv (fun x y : Cell2 p q ↦ MetaStep3 x y) d₁ d₂

/-- Derived 3-cell contractibility witness `χ_3(d₁, d₂) := can(d₁) ∘ inv(can(d₂))`
(`main.tex:647`, Theorem `thm:contractibility` at level 3). -/
@[expose]
def canonicalCell3 {A : Type u} {a b : A} {p q : Path a b}
    (d₁ d₂ : Cell2 p q) : Cell3 d₁ d₂ :=
  .comp (.step (.can d₁)) (.inv (.step (.can d₂)))

/-- Loop contraction at dimension 3 (`main.tex:659-666`, Remark `rem:loop-contract-derived`):
every 2-cell loop `d : Cell2 p p` is connected to `Cell2.refl p` by a 3-cell. -/
@[expose]
def loopContract {A : Type u} {a b : A} {p : Path a b} (d : Cell2 p p) :
    Cell3 d (.refl p) :=
  canonicalCell3 d (.refl p)

/-- Primitive higher meta-steps `MetaStep_n` for `n ≥ 4` (`main.tex:507-517`, Definition
`def:metastepn`), uniformly parameterized by the previous level's step family `S` and
canonical cell family `canon`. -/
inductive HigherMetaStep {X : Type u} (S : X → X → Type u)
    (canon : ∀ x y : X, Deriv S x y) :
    {x y : X} → Deriv S x y → Deriv S x y → Type u where
  /-- Right unit law for composition of `(n - 1)`-cells (`main.tex:511`). -/
  | vcomp_refl_right {x y : X} (c : Deriv S x y) :
      HigherMetaStep S canon (.comp c (.refl y)) c
  /-- Left unit law for composition of `(n - 1)`-cells (`main.tex:511`). -/
  | vcomp_refl_left {x y : X} (c : Deriv S x y) :
      HigherMetaStep S canon (.comp (.refl x) c) c
  /-- Associativity of composition of `(n - 1)`-cells (`main.tex:511`). -/
  | vcomp_assoc {x y z w : X}
      (c₁ : Deriv S x y) (c₂ : Deriv S y z) (c₃ : Deriv S z w) :
      HigherMetaStep S canon (.comp (.comp c₁ c₂) c₃) (.comp c₁ (.comp c₂ c₃))
  /-- Involution of `(n - 1)`-cell inverse (`main.tex:511`). -/
  | inv_inv {x y : X} (c : Deriv S x y) :
      HigherMetaStep S canon (.inv (.inv c)) c
  /-- Right inverse law for `(n - 1)`-cells (`main.tex:511`). -/
  | vcomp_inv_right {x y : X} (c : Deriv S x y) :
      HigherMetaStep S canon (.comp c (.inv c)) (.refl x)
  /-- Left inverse law for `(n - 1)`-cells (`main.tex:511`). -/
  | vcomp_inv_left {x y : X} (c : Deriv S x y) :
      HigherMetaStep S canon (.comp (.inv c) c) (.refl y)
  /-- Step coherence (`main.tex:512`). -/
  | step_eq {x y : X} (s₁ s₂ : S x y) :
      HigherMetaStep S canon (.step s₁) (.step s₂)
  /-- Higher canonicity constructor `can_n(c) : MetaStep_n(c, γ_n)` (`main.tex:513`). -/
  | can {x y : X} (c : Deriv S x y) :
      HigherMetaStep S canon c (canon x y)
  /-- Left whiskering of an `n`-cell meta-step (`main.tex:514`). -/
  | whiskerLeft {x y z : X} (c₀ : Deriv S x y) {c₁ c₂ : Deriv S y z}
      (m : HigherMetaStep S canon c₁ c₂) :
      HigherMetaStep S canon (.comp c₀ c₁) (.comp c₀ c₂)
  /-- Right whiskering of an `n`-cell meta-step (`main.tex:514`). -/
  | whiskerRight {x y z : X} {c₁ c₂ : Deriv S x y}
      (m : HigherMetaStep S canon c₁ c₂) (c₃ : Deriv S y z) :
      HigherMetaStep S canon (.comp c₁ c₃) (.comp c₂ c₃)
  /-- Congruence under inverse. -/
  | inv_congr {x y : X} {c₁ c₂ : Deriv S x y}
      (m : HigherMetaStep S canon c₁ c₂) :
      HigherMetaStep S canon (.inv c₁) (.inv c₂)

/-- Primitive 4-cell meta-steps `MetaStep_4` (`main.tex:507-517`). -/
abbrev MetaStep4 {A : Type u} {a b : A} {p q : Path a b} {d₁ d₂ : Cell2 p q}
    (m₁ m₂ : Cell3 d₁ d₂) : Type u :=
  HigherMetaStep (fun x y : Cell2 p q ↦ MetaStep3 x y) canonicalCell3 m₁ m₂

/-- Fibrewise 4-cells `Cell4 m₁ m₂` (`main.tex:519-524`, Definition: 4-cells). -/
abbrev Cell4 {A : Type u} {a b : A} {p q : Path a b} {d₁ d₂ : Cell2 p q}
    (m₁ m₂ : Cell3 d₁ d₂) : Type u :=
  Deriv (fun x y : Cell3 d₁ d₂ ↦ MetaStep4 x y) m₁ m₂

/-- One level of the uniform globular tower at dimension `k + 2` (`k = 0` is 2-cells, `k = 1`
is 3-cells, `k = 2` is 4-cells, and so on for all `k : ℕ`). -/
structure HigherLevel : Type (u + 1) where
  /-- Index type of parallel `(k + 1)`-cell boundary pairs. -/
  Base : Type u
  /-- Fibre type of `(k + 2)`-cells over each parallel boundary pair. -/
  Elem : Base → Type u
  /-- Primitive `(k + 3)`-cell meta-step relation on each fibre. -/
  StepRel : (b : Base) → Elem b → Elem b → Type u
  /-- Canonical `(k + 3)`-cell connecting any two parallel `(k + 2)`-cells in the same fibre. -/
  canon : (b : Base) → (x y : Elem b) → Deriv (StepRel b) x y

/-- Advance the globular cell tower by one dimension using `HigherMetaStep` and derived
canonicity `χ(c₁, c₂) := can(c₁) ∘ inv(can(c₂))` (`main.tex:507-532, 656`). -/
@[expose]
def HigherLevel.next (L : HigherLevel.{u}) : HigherLevel.{u} where
  Base := Σ b : L.Base, L.Elem b × L.Elem b
  Elem := fun ⟨b, x, y⟩ ↦ Deriv (L.StepRel b) x y
  StepRel := fun ⟨b, _, _⟩ c₁ c₂ ↦ HigherMetaStep (L.StepRel b) (L.canon b) c₁ c₂
  canon := fun ⟨_, _, _⟩ c₁ c₂ ↦ .comp (.step (.can c₁)) (.inv (.step (.can c₂)))

/-- Recursive family of higher cell levels starting at dimension 2 (`k = 0` gives `Cell2` with
`MetaStep3`, `k = 1` gives `Cell3` with `MetaStep4`, `k = 2` gives `Cell4` with `MetaStep5`,
and so on for all `k : ℕ`). -/
@[expose]
def higherLevel (A : Type u) : ℕ → HigherLevel.{u}
  | 0 =>
    { Base := ParallelPaths A
      Elem := fun b ↦ Cell2 b.srcPath b.tgtPath
      StepRel := fun _ d₁ d₂ ↦ MetaStep3 d₁ d₂
      canon := fun _ d₁ d₂ ↦ canonicalCell3 d₁ d₂ }
  | k + 1 => (higherLevel A k).next

/-- Bundled `n`-cells `Cell n A` at every dimension `n : ℕ` (`main.tex:367-532`):
* `n = 0`: points of `A`
* `n = 1`: bundled paths `(a, b, p) : Cell1 A`
* `n = k + 2`: bundled `(k + 2)`-cells `Σ b : (higherLevel A k).Base, (higherLevel A k).Elem b`. -/
@[expose]
def Cell : ℕ → Type u → Type u
  | 0, A => Cell0 A
  | 1, A => Cell1 A
  | k + 2, A => Σ b : (higherLevel A k).Base, (higherLevel A k).Elem b

/-! ### Non-Truncation and Non-Indiscreteness Witnesses -/

/-- 2-cells are genuine data, not propositions (`main.tex:412-416`, Remark: Derivations as data):
for any path `p`, `Cell2.refl p` and `Cell2.inv (Cell2.refl p)` are distinct 2-cells. -/
theorem cell2_nontrivial {A : Type u} {a b : A} (p : Path a b) :
    ∃ d₁ d₂ : Cell2 p p, d₁ ≠ d₂ :=
  ⟨.refl p, .inv (.refl p), fun h ↦ by cases h⟩

/-- 3-cells are genuine data, not propositions (`main.tex:1117-1125`, Remark: Non-truncation):
for any 2-cell `d`, `Deriv.refl d` and `Deriv.inv (Deriv.refl d)` are distinct 3-cells. -/
theorem cell3_nontrivial {A : Type u} {a b : A} {p q : Path a b} (d : Cell2 p q) :
    ∃ α₁ α₂ : Cell3 d d, α₁ ≠ α₂ :=
  ⟨.refl d, .inv (.refl d), fun h ↦ by cases h⟩

/-- Non-indiscreteness of 2-cells (`main.tex:554-559, 1214`, Remark `rem:not-all-parallel`):
for any point `a : A`, there exist parallel paths `p, q : Path a a` with NO 2-cell connecting
them (`IsEmpty (Cell2 p q)`). -/
theorem exists_parallel_isEmpty_cell2 {A : Type u} (a : A) :
    ∃ p q : Path a a, IsEmpty (Cell2 p q) := by
  rcases exists_not_rwEq_parallel a with ⟨p, q, hneq⟩
  exact ⟨p, q, ⟨fun d ↦ hneq d.toRwEq⟩⟩

end

end Papers.arxiv_2512_00657
