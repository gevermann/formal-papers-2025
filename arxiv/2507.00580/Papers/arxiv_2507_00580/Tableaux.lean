module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Parvathi, A. Tamilselvi, D. Hepsi,
   "Study of $p$-Young tableaux, Robinson-Schensted correspondence and the lacunary Cauchy
   identity of group algebras $KG_{r}$ and $KSG_{r}$", arXiv:2507.00580,
   https://arxiv.org/abs/2507.00580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_00580/README.md.
-/

public import Papers.arxiv_2507_00580.HookStrata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard $p$-Young Tableaux and Integer Assignment

This module formalizes Section 3 (up to Section 3.1) of M. Parvathi, A. Tamilselvi, and
D. Hepsi, *Study of $p$-Young tableaux, Robinson-Schensted correspondence and the lacunary
Cauchy identity of group algebras $KG_r$ and $KSG_r$* (`arXiv:2507.00580v1`):

- **Definition 3.1**: genuine combinatorial carriers `SYTpGr` and `SYTpSGr`
  representing standard $p$-Young tableaux of shape $\mu$ as nested Bratteli hook-block chains
  of `YoungDiagram`s equipped with positive-integer cell-filling maps `(row, col) ↦ entry`
  that are constant on each block and strictly increasing along blocks of row $0$ and column $0$.
- **Examples 3.2 & 3.3**: concrete verification of the six $1$-dimensional tableaux of shape
  $\lambda(6, k) \in V^2_0$ for $p = 3$ and the block-extension tableaux in $W^2_1$.
- **Definition 3.2**: block-type numbering `blockTypeNumber` on
  hook blocks $B_{p^k(p - 1 - t), p^k t}$ and its bijection `blockTypeNumberEquiv`.
- **Section 3.1 Integer Assignment $P_j$**: exact bijections
  `tableauIndexGr : SYTpGr p r μ ≃ Fin (irrepDimGr p r μ)` and
  `tableauIndexSGr : SYTpSGr p r μ ≃ Fin (irrepDimSGr p r μ)` implementing Cases (a) and (b)
  (Steps 1–4), verified on the concrete tableaux of Example 3.5.

## Main declarations

- `Papers.arxiv_2507_00580.SYTpGr`, `Papers.arxiv_2507_00580.SYTpSGr`: standard
  $p$-Young tableaux for $G_r$ and $SG_r$.
- `Papers.arxiv_2507_00580.blockTypeNumber`,
  `Papers.arxiv_2507_00580.blockTypeNumberEquiv`: Definition 3.2 block-type numbering.
- `Papers.arxiv_2507_00580.tableauIndexGr`, `Papers.arxiv_2507_00580.tableauNumberGr`,
  `Papers.arxiv_2507_00580.tableauIndexSGr`, `Papers.arxiv_2507_00580.tableauNumberSGr`:
  Section 3.1 integer assignment $P_j$ and bijections with representation basis indices.

## Source correspondence

- `Paper2rsl.tex`, lines 226–238 (Definition 3.1 `\label{std}`): `IsValidBlockChainGr`,
  `IsValidBlockChainSGr`, `SYTpGr`, `SYTpSGr`, `SYTpGr.entry_mono`.
- `Paper2rsl.tex`, lines 239–289 (Examples 3.2 & 3.3): `example_3_2_stratumV0_unique`,
  `example_3_3_stratumWs_entries`.
- `Paper2rsl.tex`, lines 291–299 (Definition 3.2 `\label{Definition pob}`): `blockTypeNumber`,
  `blockTypeNumber_sub_mid`, `blockTypeNumber_add_mid`, `blockTypeNumberEquiv`.
- `Paper2rsl.tex`, lines 303–407 (Section 3.1 integer assignment): `caseABaseNumber`,
  `caseAIndex`, `caseBIndex`, `tableauNumberGr`, `tableauIndexGr`, `tableauNumberSGr`,
  `tableauIndexSGr`.
- `Paper2rsl.tex`, lines 448–544 (Example 3.5 tableau numbering):
  `example_3_5_tableau_numbers_and_rows`.
-/

public section

namespace Papers.arxiv_2507_00580

/-! ### Part 1: Block Monotonicity and Cell-Filling Maps from Young-Diagram Chains -/

/-- Adding any hook block $B_{m, n}$ to a valid hook diagram $\lambda(k, i)$ ($i < k$) enlarges
it with respect to cell inclusion. -/
theorem hookDiagram_le_addHookBlock {k i : ℕ} (hi : i < k) (B : HookBlock) :
    hookDiagram k i ≤ addHookBlock (hookDiagram k i) B := by
  rw [addHookBlock_hookDiagram hi]
  intro ⟨r, c⟩ hc
  rw [mem_hookDiagram_iff hi] at hc
  rw [mem_hookDiagram_iff (by omega)]
  omega

/-- Cell-filling map induced by a chain of `YoungDiagram`s ending at $\mu$: every cell $c \in \mu$
receives the $1$-based index of the first diagram in `chain` containing $c$ (and cells outside
$\mu$ receive $0$). -/
def chainCellEntry (chain : List YoungDiagram) (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  if c ∈ μ then chain.findIdx (fun ν ↦ decide (c ∈ ν)) + 1 else 0

theorem chainCellEntry_def (chain : List YoungDiagram) (μ : YoungDiagram) (c : ℕ × ℕ) :
    chainCellEntry chain μ c =
      if c ∈ μ then chain.findIdx (fun ν ↦ decide (c ∈ ν)) + 1 else 0 := by rfl

@[simp]
theorem chainCellEntry_of_not_mem (chain : List YoungDiagram) {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∉ μ) : chainCellEntry chain μ c = 0 := by
  simp [chainCellEntry, hc]

theorem chainCellEntry_pos_of_mem (chain : List YoungDiagram) {μ : YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∈ μ) : 1 ≤ chainCellEntry chain μ c := by
  simp [chainCellEntry, hc]

private theorem findIdx_le_of_imp {α : Type*} (l : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ l, p x = true → q x = true) :
    l.findIdx q ≤ l.findIdx p := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.findIdx_cons]
      by_cases hp : p a = true
      · simp [hp, hpq a List.mem_cons_self hp]
      · by_cases hq : q a = true
        · simp [hp, hq]
        · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte]
          exact Nat.add_le_add_right (ih (fun x hx ↦ hpq x (List.mem_cons_of_mem a hx))) 1

/-- Because every `YoungDiagram` in `chain` is a lower set, `chainCellEntry` is weakly increasing
along rows and columns inside $\mu$. -/
theorem chainCellEntry_mono (chain : List YoungDiagram) {μ : YoungDiagram}
    {c₁ c₂ : ℕ × ℕ} (hle : c₁ ≤ c₂) (hc₂ : c₂ ∈ μ) :
    chainCellEntry chain μ c₁ ≤ chainCellEntry chain μ c₂ := by
  have hc₁ : c₁ ∈ μ := μ.isLowerSet hle hc₂
  simp only [chainCellEntry, hc₁, hc₂, ↓reduceIte]
  refine Nat.add_le_add_right (findIdx_le_of_imp chain _ _ (fun ν _ hν ↦ ?_)) 1
  simp only [decide_eq_true_eq] at hν ⊢; exact ν.isLowerSet hle hν

private theorem findIdx_eq_of_get {α : Type*} {l : List α} {p : α → Bool} (b : Fin l.length)
    (htrue : p (l.get b) = true)
    (hfalse : ∀ i : Fin l.length, i.1 < b.1 → p (l.get i) = false) :
    l.findIdx p = b.1 := by
  induction l with
  | nil => exact Fin.elim0 b
  | cons a tl ih =>
      rcases b with ⟨_ | b', hb⟩
      · have ha : p a = true := by simpa using htrue
        simp [List.findIdx_cons, ha]
      · have ha : p a = false := by simpa using hfalse ⟨0, Nat.succ_pos _⟩ (Nat.succ_pos b')
        simp only [List.findIdx_cons, ha, Bool.false_eq_true, ↓reduceIte]; congr 1
        refine ih ⟨b', Nat.lt_of_succ_lt_succ hb⟩ (by simpa using htrue) (fun i hi ↦ ?_)
        simpa using hfalse i.succ (Nat.succ_lt_succ hi)

/-- On any chain of `YoungDiagram`s, a cell $c \in \mu$ lying in `chain[b]` and in no earlier
diagram `chain[i]` ($i < b$) receives the exact block label $b + 1$. -/
theorem chainCellEntry_eq_blockLabel {chain : List YoungDiagram} {μ : YoungDiagram}
    {c : ℕ × ℕ} (hc : c ∈ μ) (b : Fin chain.length)
    (hmem : c ∈ chain.get b)
    (hprev : ∀ i : Fin chain.length, i.1 < b.1 → c ∉ chain.get i) :
    chainCellEntry chain μ c = b.1 + 1 := by
  simp only [chainCellEntry, hc, ↓reduceIte]; congr 1
  exact findIdx_eq_of_get b (decide_eq_true hmem) (fun i hi ↦ decide_eq_false (hprev i hi))

/-! ### Part 2: Bratteli Block Chains and Genuine `SYTpGr` / `SYTpSGr` Carriers -/

/-- Valid Bratteli block chain of length $2s$ ending at $\mu \in V^r_s$ ($1 \le s \le r$),
following Definition 3.1 and Steps 1–3 of Section 3.1. -/
def IsValidBlockChainVs (p r : ℕ) : ℕ → YoungDiagram → List YoungDiagram → Prop
  | 0, _, _ => False
  | 1, μ, chain =>
      μ ∈ stratumVs p r 1 ∧
      ∃ l₀ < p ^ (r - 1) * (p - 1), ∃ t₀ ≤ p - 2,
        let μ₀ := hookDiagram (p ^ (r - 1) * (p - 1)) l₀
        μ = addHookBlock μ₀ ⟨p ^ (r - 1) * t₀, p ^ (r - 1) * (p - 2 - t₀)⟩ ∧
        chain = [μ₀, μ]
  | s + 2, μ, chain =>
      μ ∈ stratumVs p r (s + 2) ∧
      ∃ chainPrev μPrev μMid, ∃ a < p, ∃ t < p,
        IsValidBlockChainVs p (r - 1) (s + 1) μPrev chainPrev ∧
        μMid ∈ stratumWs p r (s + 1) ∧
        μMid = addHookBlock μPrev ⟨p ^ (r - (s + 2)) * (p - 1 - a), p ^ (r - (s + 2)) * a⟩ ∧
        μ = addHookBlock μMid ⟨p ^ (r - (s + 2)) * (p - 1 - t), p ^ (r - (s + 2)) * t⟩ ∧
        chain = chainPrev ++ [μMid, μ]

/-- Valid Bratteli block chain of length $2s + 1$ ending at $\mu \in W^r_s$ ($1 \le s \le r - 1$),
obtained by adding one hook block of size $p^{r - s - 1}(p - 1)$ to a valid chain in
$V^{r - 1}_s$. -/
def IsValidBlockChainWs (p r s : ℕ) (μ : YoungDiagram) (chain : List YoungDiagram) : Prop :=
  1 ≤ s ∧ s + 1 ≤ r ∧ μ ∈ stratumWs p r s ∧
  ∃ chainPrev μPrev, ∃ a < p,
    IsValidBlockChainVs p (r - 1) s μPrev chainPrev ∧
    μ = addHookBlock μPrev ⟨p ^ (r - s - 1) * (p - 1 - a), p ^ (r - s - 1) * a⟩ ∧
    chain = chainPrev ++ [μ]

/-- Valid Bratteli block chain for a shape $\mu \in \Lambda_1(r)$ in $G_r$
(Definition 3.1 `\label{std}`). -/
def IsValidBlockChainGr (p r : ℕ) (μ : YoungDiagram) (chain : List YoungDiagram) : Prop :=
  (μ ∈ stratumV0 p r ∧ chain = [μ]) ∨
  (∃ s ∈ Finset.Icc 1 r, IsValidBlockChainVs p r s μ chain)

/-- Valid Bratteli block chain for a shape $\mu \in \Lambda_2(r)$ in $SG_r$
(Definition 3.1 `\label{std}`). -/
def IsValidBlockChainSGr (p r : ℕ) (μ : YoungDiagram) (chain : List YoungDiagram) : Prop :=
  (μ ∈ stratumW0 p r ∧ chain = [μ]) ∨
  (∃ s ∈ Finset.Icc 1 (r - 1), IsValidBlockChainWs p r s μ chain)

/-- A standard $p$-Young tableau ($\mathrm{SYT}_p$) of shape $\mu$ at level $r$ for $G_r$
(Definition 3.1 `\label{std}`): a valid nested Bratteli hook-block chain of `YoungDiagram`s
together with its positive-integer cell-filling map `entry`. -/
@[ext]
structure SYTpGr (p r : ℕ) (μ : YoungDiagram) where
  /-- Strictly nested sequence of hook `YoungDiagram`s forming the $p$-blocks of $\mu$. -/
  chain : List YoungDiagram
  /-- Positive-integer cell filling `(row, col) ↦ entry` ($0$ outside $\mu$). -/
  entry : ℕ × ℕ → ℕ
  /-- Validity of the Bratteli hook-block chain ending at $\mu$. -/
  validChain : IsValidBlockChainGr p r μ chain
  /-- Each block receives a constant positive integer strictly increasing along blocks. -/
  entry_eq : ∀ c, entry c = chainCellEntry chain μ c

/-- A standard $p$-Young tableau ($\mathrm{SYT}_p$) of shape $\mu$ at level $r$ for $SG_r$
(Definition 3.1 `\label{std}`). -/
@[ext]
structure SYTpSGr (p r : ℕ) (μ : YoungDiagram) where
  /-- Strictly nested sequence of hook `YoungDiagram`s forming the $p$-blocks of $\mu$. -/
  chain : List YoungDiagram
  /-- Positive-integer cell filling `(row, col) ↦ entry` ($0$ outside $\mu$). -/
  entry : ℕ × ℕ → ℕ
  /-- Validity of the Bratteli hook-block chain ending at $\mu$. -/
  validChain : IsValidBlockChainSGr p r μ chain
  /-- Each block receives a constant positive integer strictly increasing along blocks. -/
  entry_eq : ∀ c, entry c = chainCellEntry chain μ c

theorem SYTpGr.ext_chain {p r : ℕ} {μ : YoungDiagram} {T₁ T₂ : SYTpGr p r μ}
    (h : T₁.chain = T₂.chain) : T₁ = T₂ := by
  ext c; · rw [h]
  · rw [T₁.entry_eq, T₂.entry_eq, h]

theorem SYTpSGr.ext_chain {p r : ℕ} {μ : YoungDiagram} {T₁ T₂ : SYTpSGr p r μ}
    (h : T₁.chain = T₂.chain) : T₁ = T₂ := by
  ext c; · rw [h]
  · rw [T₁.entry_eq, T₂.entry_eq, h]

instance instDecidableEqSYTpGr (p r : ℕ) (μ : YoungDiagram) : DecidableEq (SYTpGr p r μ) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.chain = T₂.chain)
    ⟨SYTpGr.ext_chain, fun h ↦ congrArg SYTpGr.chain h⟩

instance instDecidableEqSYTpSGr (p r : ℕ) (μ : YoungDiagram) : DecidableEq (SYTpSGr p r μ) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.chain = T₂.chain)
    ⟨SYTpSGr.ext_chain, fun h ↦ congrArg SYTpSGr.chain h⟩

/-- Every cell inside $\mu$ receives a positive integer in a `SYTpGr` tableau. -/
theorem SYTpGr.entry_pos_of_mem {p r : ℕ} {μ : YoungDiagram} (T : SYTpGr p r μ)
    {c : ℕ × ℕ} (hc : c ∈ μ) : 1 ≤ T.entry c := by
  rw [T.entry_eq]; exact chainCellEntry_pos_of_mem T.chain hc

/-- Cell entries of any `SYTpGr` tableau weakly increase along rows and columns of $\mu$. -/
theorem SYTpGr.entry_mono {p r : ℕ} {μ : YoungDiagram} (T : SYTpGr p r μ)
    {c₁ c₂ : ℕ × ℕ} (hle : c₁ ≤ c₂) (hc₂ : c₂ ∈ μ) :
    T.entry c₁ ≤ T.entry c₂ := by
  rw [T.entry_eq, T.entry_eq]; exact chainCellEntry_mono T.chain hle hc₂

/-- Cell entries of any `SYTpSGr` tableau weakly increase along rows and columns of $\mu$. -/
theorem SYTpSGr.entry_mono {p r : ℕ} {μ : YoungDiagram} (T : SYTpSGr p r μ)
    {c₁ c₂ : ℕ × ℕ} (hle : c₁ ≤ c₂) (hc₂ : c₂ ∈ μ) :
    T.entry c₁ ≤ T.entry c₂ := by
  rw [T.entry_eq, T.entry_eq]; exact chainCellEntry_mono T.chain hle hc₂

theorem IsValidBlockChainVs.mem_stratumVs {p r s : ℕ} {μ : YoungDiagram}
    {chain : List YoungDiagram} (h : IsValidBlockChainVs p r s μ chain) :
    μ ∈ stratumVs p r s := by
  cases s with
  | zero => exact False.elim h
  | succ s' => cases s' <;> exact h.1

theorem IsValidBlockChainVs.length_eq {p r s : ℕ} {μ : YoungDiagram}
    {chain : List YoungDiagram} (h : IsValidBlockChainVs p r s μ chain) :
    chain.length = 2 * s := by
  induction s generalizing r μ chain with
  | zero => exact False.elim h
  | succ s' ih =>
      cases s' with
      | zero => rcases h with ⟨_, _, _, _, _, _, rfl⟩; rfl
      | succ s'' =>
          rcases h with ⟨_, chainPrev, _, _, _, _, _, _, hprev, _, _, _, rfl⟩
          rw [List.length_append, ih hprev]; simp; omega

/-- Canonical $1$-block standard $p$-Young tableau on $\mu \in V^r_0$, filling every box of $\mu$
with $1$ (Definition 3.1 item 2 & Example 3.2). -/
def sytpGrOfMemStratumV0 {p r : ℕ} {μ : YoungDiagram} (hμ : μ ∈ stratumV0 p r) :
    SYTpGr p r μ := ⟨[μ], chainCellEntry [μ] μ, Or.inl ⟨hμ, rfl⟩, fun _ ↦ rfl⟩

/-- Canonical $1$-block standard $p$-Young tableau on $\mu \in W^r_0$, filling every box of $\mu$
with $1$. -/
def sytpSGrOfMemStratumW0 {p r : ℕ} {μ : YoungDiagram} (hμ : μ ∈ stratumW0 p r) :
    SYTpSGr p r μ := ⟨[μ], chainCellEntry [μ] μ, Or.inl ⟨hμ, rfl⟩, fun _ ↦ rfl⟩

@[simp]
theorem sytpGrOfMemStratumV0_entry {p r : ℕ} {μ : YoungDiagram} (hμ : μ ∈ stratumV0 p r)
    {c : ℕ × ℕ} (hc : c ∈ μ) :
    (sytpGrOfMemStratumV0 hμ).entry c = 1 := by
  simp [sytpGrOfMemStratumV0, chainCellEntry, hc]

/-- Uniqueness of the standard $p$-Young tableau for $\mu \in V^r_0$ when $p \ge 3$ is odd. -/
theorem eq_sytpGrOfMemStratumV0 {p r : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    {μ : YoungDiagram} (hμ : μ ∈ stratumV0 p r) (T : SYTpGr p r μ) :
    T = sytpGrOfMemStratumV0 hμ := by
  apply SYTpGr.ext_chain
  rcases T.validChain with ⟨_, hch⟩ | ⟨s, hs, hvs⟩
  · exact hch
  · exfalso; rw [Finset.mem_Icc] at hs
    exact Finset.disjoint_left.mp (disjoint_stratumV0_stratumVs hodd hp hs.1) hμ hvs.mem_stratumVs

/-- Uniqueness of the standard $p$-Young tableau for $\mu \in W^r_0$ when $p \ge 3$ is odd. -/
theorem eq_sytpSGrOfMemStratumW0 {p r : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    {μ : YoungDiagram} (hμ : μ ∈ stratumW0 p r) (T : SYTpSGr p r μ) :
    T = sytpSGrOfMemStratumW0 hμ := by
  apply SYTpSGr.ext_chain
  rcases T.validChain with ⟨_, hch⟩ | ⟨s, hs, hws⟩
  · exact hch
  · exfalso; rw [Finset.mem_Icc] at hs
    exact Finset.disjoint_left.mp (disjoint_stratumW0_stratumWs hodd hp hs.1) hμ hws.2.2.1

/-- Concrete verification of Example 3.2 (`Paper2rsl.tex`, lines 239–269): for $p = 3, r = 2$ and
every $0 \le k < 6$, $\lambda(6, k) \in V^2_0$ admits a unique $\mathrm{SYT}_3$ whose cells are
all filled with $1$. -/
theorem example_3_2_stratumV0_unique (k : ℕ) (hk : k < 6) :
    ∃! T : SYTpGr 3 2 (hookDiagram 6 k),
      ∀ c ∈ hookDiagram 6 k, T.entry c = 1 := by
  have hsz : sizeV0 3 2 = 6 := by rw [sizeV0_def, unitOrder_def]; decide
  have hmem : hookDiagram 6 k ∈ stratumV0 3 2 := by
    rw [mem_stratumV0_iff, hsz]; exact ⟨k, hk, rfl⟩
  refine ⟨sytpGrOfMemStratumV0 hmem, fun c hc ↦ sytpGrOfMemStratumV0_entry hmem hc, ?_⟩
  intro T _; exact eq_sytpGrOfMemStratumV0 ⟨1, rfl⟩ (by decide) hmem T

/-! ### Part 3: Explicit Parametrization of Valid Bratteli Chains -/

/-- Explicit top-down construction of the length-$2s$ Bratteli chain ending at
$\lambda(\mathrm{sizeVs}\;p\;r\;s,\; \mathrm{legMinVs}\;p\;r\;s + r_0) \in V^r_s$ from the base
choice `t₀ : Fin (p - 1)` and top-down block choices `ts : Fin (s - 1) → Fin p`. -/
def buildChainVs (p r : ℕ) : (s : ℕ) → ℕ → Fin (p - 1) → (Fin (s - 1) → Fin p) →
    List YoungDiagram
  | 0, _, _, _ => []
  | 1, r₀, t₀, _ =>
      let q := p ^ (r - 1)
      let μ₀ := hookDiagram (q * (p - 1)) (q * t₀.1 + r₀)
      [μ₀, addHookBlock μ₀ ⟨q * t₀.1, q * (p - 2 - t₀.1)⟩]
  | s + 2, r₀, t₀, ts =>
      let q := p ^ (r - (s + 2))
      let t := (ts ⟨0, by omega⟩).1
      let prev := buildChainVs p (r - 1) (s + 1) r₀ t₀ (fun m ↦ ts ⟨m.1 + 1, by omega⟩)
      let μPrev := hookDiagram (sizeVs p (r - 1) (s + 1)) (legMinVs p (r - 1) (s + 1) + r₀)
      let μMid := addHookBlock μPrev ⟨q * t, q * (p - 1 - t)⟩
      let μTop := addHookBlock μMid ⟨q * (p - 1 - t), q * t⟩
      prev ++ [μMid, μTop]

private theorem mul_pred2_add_self {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    q * (p - 2) + q = q * (p - 1) := by
  have h : (p - 2) + 1 = p - 1 := by omega
  calc q * (p - 2) + q = q * ((p - 2) + 1) := by ring
    _ = q * (p - 1) := by rw [h]

private theorem mul_pred1_add_self {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    q * (p - 1) + q = q * p := by
  have h : (p - 1) + 1 = p := by omega
  calc q * (p - 1) + q = q * ((p - 1) + 1) := by ring
    _ = q * p := by rw [h]

private theorem add_two_blocks_vs {p r s r₀ t : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    (hsr : s + 1 ≤ r) (hr₀ : r₀ < p ^ (r - (s + 1))) (ht : t < p) :
    let q := p ^ (r - (s + 1))
    let μPrev := hookDiagram (sizeVs p (r - 1) s) (legMinVs p (r - 1) s + r₀)
    let μMid := addHookBlock μPrev ⟨q * t, q * (p - 1 - t)⟩
    (μMid = hookDiagram (sizeWs p r s) (legMinWs p r s + r₀ + q * (p - 1 - t)) ∧
      μMid ∈ stratumWs p r s) ∧
    addHookBlock μMid ⟨q * (p - 1 - t), q * t⟩ =
      hookDiagram (sizeVs p r (s + 1)) (legMinVs p r (s + 1) + r₀) := by
  intro q μPrev μMid
  have hq_def : p ^ (r - (s + 1)) = q := rfl
  have hq_eq : p ^ ((r - 1) - s) = q := by rw [← hq_def]; congr 1; omega
  have hq_ws : p ^ (r - s - 1) = q := rfl
  have hr₀' : r₀ < q := hr₀
  have hleg_prev_lt : legMinVs p (r - 1) s + r₀ < sizeVs p (r - 1) s := by
    have hmax := legMinVs_add_pow_eq_legMaxVs (p := p) (r := r - 1) (s := s) hp hs
    have hle := legMaxVs_le_sizeVs (p := p) (r := r - 1) (s := s) hp hs
    rw [hq_eq] at hmax; omega
  have hmid_eq : μMid = hookDiagram (sizeWs p r s) (legMinWs p r s + r₀ + q * (p - 1 - t)) := by
    dsimp [μMid, μPrev]; rw [addHookBlock_hookDiagram hleg_prev_lt]; dsimp; congr 1
    · rw [sizeVs_def, sizeWs_def, hq_eq, hq_ws]
      have h1 : 2 * s + 1 ≤ 2 * s * p := by nlinarith
      have h2 : 2 * (s + 1) ≤ (2 * s + 1) * p := by nlinarith
      have h3 : t ≤ p - 1 := by omega
      have h4 : 1 ≤ p := by omega
      zify [h1, h2, h3, h4]; ring
    · rw [legMinVs_def, legMinWs_def, hq_eq, hq_ws]
  have hpow_rs : p ^ (r - s) = q * p := by
    have hexp : r - s = (r - (s + 1)) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ]
  have hqp : q * (p - 1) + q = q * p := mul_pred1_add_self (by omega) q
  have hmul_pt : q * (p - 1 - t) ≤ q * (p - 1) := Nat.mul_le_mul_left q (by omega)
  have hmid_mem : μMid ∈ stratumWs p r s := by
    rw [hmid_eq, mem_stratumWs_iff]
    refine ⟨legMinWs p r s + r₀ + q * (p - 1 - t), ⟨by omega, ?_⟩, rfl⟩
    rw [← legMinWs_add_pow_eq_legMaxWs hp hs hsr, hpow_rs]; omega
  refine ⟨⟨hmid_eq, hmid_mem⟩, ?_⟩
  rw [hmid_eq]
  have hleg_mid_lt : legMinWs p r s + r₀ + q * (p - 1 - t) < sizeWs p r s := by
    have hle := legMaxWs_le_sizeWs (p := p) (r := r) (s := s) hp hs
    rw [← legMinWs_add_pow_eq_legMaxWs hp hs hsr, hpow_rs] at hle; omega
  rw [addHookBlock_hookDiagram hleg_mid_lt]; dsimp; congr 1
  · rw [sizeWs_def, sizeVs_def, hq_ws, hq_def]
    have h1 : 2 * (s + 1) ≤ (2 * s + 1) * p := by nlinarith
    have h2 : 2 * (s + 1) + 1 ≤ 2 * (s + 1) * p := by nlinarith
    have h3 : t ≤ p - 1 := by omega
    have h4 : 1 ≤ p := by omega
    zify [h1, h2, h3, h4]; ring
  · rw [legMinWs_def, legMinVs_def, hq_ws, hq_def]
    have h1 : s + 1 ≤ s * p := by nlinarith
    have h2 : s + 2 ≤ (s + 1) * p := by nlinarith
    have h3 : t ≤ p - 1 := by omega
    have h4 : 1 ≤ p := by omega
    zify [h1, h2, h3, h4]; ring

theorem isValidBlockChainVs_buildChainVs {p r s r₀ : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    (hsr : s ≤ r) (hr₀ : r₀ < p ^ (r - s)) (t₀ : Fin (p - 1)) (ts : Fin (s - 1) → Fin p) :
    IsValidBlockChainVs p r s (hookDiagram (sizeVs p r s) (legMinVs p r s + r₀))
      (buildChainVs p r s r₀ t₀ ts) := by
  induction s generalizing r with
  | zero => omega
  | succ s' ih =>
      cases s' with
      | zero =>
          let q := p ^ (r - 1)
          have hq_def : p ^ (r - 1) = q := rfl
          have hr₀' : r₀ < q := hr₀
          have ht₀ : t₀.1 ≤ p - 2 := by omega
          have hmul : q * t₀.1 ≤ q * (p - 2) := Nat.mul_le_mul_left q ht₀
          have hqp : q * (p - 2) + q = q * (p - 1) := mul_pred2_add_self (by omega) q
          have hl₀_lt : q * t₀.1 + r₀ < q * (p - 1) := by omega
          have hμ_eq : hookDiagram (sizeVs p r 1) (legMinVs p r 1 + r₀) =
              addHookBlock (hookDiagram (q * (p - 1)) (q * t₀.1 + r₀))
                ⟨q * t₀.1, q * (p - 2 - t₀.1)⟩ := by
            rw [addHookBlock_hookDiagram hl₀_lt]; dsimp; congr 1
            · rw [sizeVs_def, hq_def]
              have hp2 : 2 ≤ p := by omega
              have hp1 : 1 ≤ p := by omega
              have h1 : 3 ≤ 2 * p := by omega
              zify [hp2, hp1, h1, ht₀]; ring
            · rw [legMinVs_def, hq_def]
              have hsub : 1 * p - (1 + 1) = p - 2 := by omega
              have hsplit : p - 2 = t₀.1 + (p - 2 - t₀.1) := by omega
              rw [hsub]; conv_lhs => rw [hsplit, mul_add]
              ring
          have hmem : hookDiagram (sizeVs p r 1) (legMinVs p r 1 + r₀) ∈ stratumVs p r 1 := by
            rw [mem_stratumVs_iff]; refine ⟨legMinVs p r 1 + r₀, ⟨Nat.le_add_right _ _, ?_⟩, rfl⟩
            rw [← legMinVs_add_pow_eq_legMaxVs hp le_rfl]; exact Nat.add_lt_add_left hr₀ _
          refine ⟨hmem, q * t₀.1 + r₀, hl₀_lt, t₀.1, ht₀, hμ_eq, ?_⟩
          simp [buildChainVs, ← hμ_eq, q]
      | succ s'' =>
          have hs_prev : 1 ≤ s'' + 1 := by omega
          have hr₀_prev : r₀ < p ^ ((r - 1) - (s'' + 1)) := by
            have hexp : (r - 1) - (s'' + 1) = r - (s'' + 2) := by omega
            rwa [hexp]
          have hprev := ih hs_prev (by omega) hr₀_prev (fun m ↦ ts ⟨m.1 + 1, by omega⟩)
          have hblocks := add_two_blocks_vs (r₀ := r₀) (t := (ts ⟨0, by omega⟩).1) hp hs_prev
            (by omega : (s'' + 1) + 1 ≤ r) hr₀ (ts ⟨0, by omega⟩).2
          have hmem : hookDiagram (sizeVs p r (s'' + 2)) (legMinVs p r (s'' + 2) + r₀) ∈
              stratumVs p r (s'' + 2) := by
            rw [mem_stratumVs_iff]
            refine ⟨legMinVs p r (s'' + 2) + r₀, ⟨Nat.le_add_right _ _, ?_⟩, rfl⟩
            rw [← legMinVs_add_pow_eq_legMaxVs hp (by omega)]; exact Nat.add_lt_add_left hr₀ _
          refine ⟨hmem, _, _, _, p - 1 - (ts ⟨0, by omega⟩).1, by omega,
            (ts ⟨0, by omega⟩).1, (ts ⟨0, by omega⟩).2,
            hprev, hblocks.1.2, ?_, hblocks.2.symm, ?_⟩
          · congr 2
            have hsub : p - 1 - (p - 1 - (ts ⟨0, by omega⟩).1) = (ts ⟨0, by omega⟩).1 := by omega
            rw [hsub]
          · dsimp only [buildChainVs]; rw [hblocks.2]

private theorem existsUnique_param_of_isValidBlockChainVs {p r s r₀ : ℕ} (hp : 3 ≤ p)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr₀ : r₀ < p ^ (r - s)) {chain : List YoungDiagram}
    (h : IsValidBlockChainVs p r s (hookDiagram (sizeVs p r s) (legMinVs p r s + r₀)) chain) :
    ∃! param : Fin (p - 1) × (Fin (s - 1) → Fin p),
      buildChainVs p r s r₀ param.1 param.2 = chain := by
  induction s generalizing r chain with
  | zero => omega
  | succ s' ih =>
      cases s' with
      | zero =>
          let q := p ^ (r - 1)
          have hq_def : p ^ (r - 1) = q := rfl
          have hr₀' : r₀ < q := hr₀
          have hq_pos : 0 < q := pow_pos (by omega) _
          rcases h with ⟨_, l₀, hl₀_lt, t₀, ht₀, hμ_eq, rfl⟩
          rw [hq_def] at hl₀_lt hμ_eq
          have hμ_orig := hμ_eq
          rw [addHookBlock_hookDiagram hl₀_lt] at hμ_eq
          have hμ_lt : legMinVs p r 1 + r₀ < sizeVs p r 1 := by
            have hle := legMaxVs_le_sizeVs (p := p) (r := r) (s := 1) hp le_rfl
            rw [← legMinVs_add_pow_eq_legMaxVs hp le_rfl, hq_def] at hle; omega
          have hl₀_eq_leg : legMinVs p r 1 + r₀ = l₀ + q * (p - 2 - t₀) :=
            ((hookDiagram_eq_iff hμ_lt (by dsimp at *; omega)).mp hμ_eq).2
          have hmin1 : legMinVs p r 1 = q * (p - 2) := by
            rw [legMinVs_def, hq_def]; congr 1; omega
          have hmul_split : q * (p - 2) = q * t₀ + q * (p - 2 - t₀) := by
            have h : p - 2 = t₀ + (p - 2 - t₀) := by omega
            conv_lhs => rw [h, mul_add]
          have hl₀_val : l₀ = q * t₀ + r₀ := by linarith
          refine ⟨⟨⟨t₀, by omega⟩, Fin.elim0⟩, ?_, ?_⟩
          · dsimp only [buildChainVs]; rw [hq_def, ← hl₀_val, ← hμ_orig]
          · rintro ⟨t₀', ts'⟩ hch
            dsimp [buildChainVs] at hch; rw [hq_def] at hch
            simp only [List.cons.injEq] at hch
            have hmul' : q * t₀'.1 ≤ q * (p - 2) := Nat.mul_le_mul_left q (by omega)
            have hqp : q * (p - 2) + q = q * (p - 1) := mul_pred2_add_self (by omega) q
            have hl_eq : q * t₀'.1 + r₀ = l₀ :=
              ((hookDiagram_eq_iff (by omega) hl₀_lt).mp hch.1).2
            rw [hl₀_val] at hl_eq
            have ht_eq : t₀'.1 = t₀ :=
              Nat.eq_of_mul_eq_mul_left hq_pos (Nat.add_right_cancel hl_eq)
            ext : 1; · exact Fin.ext ht_eq
            · ext x; exact Fin.elim0 x
      | succ s'' =>
          let q := p ^ (r - (s'' + 2))
          have hq_def : p ^ (r - (s'' + 2)) = q := rfl
          have hr₀' : r₀ < q := hr₀
          have hq_pos : 0 < q := pow_pos (by omega) _
          rcases h with ⟨_, chainPrev, μPrev, μMid, a, ha, t, ht, hprev,
            _, hmid_eq, htop_eq, rfl⟩
          rw [hq_def] at hmid_eq htop_eq
          rcases mem_stratumVs_iff.mp hprev.mem_stratumVs with
            ⟨lPrev, ⟨hlPrev_min, hlPrev_max⟩, hμPrev_eq⟩
          have hq_prev : p ^ ((r - 1) - (s'' + 1)) = q := by rw [← hq_def]; congr 1; omega
          rw [← legMinVs_add_pow_eq_legMaxVs hp (by omega), hq_prev] at hlPrev_max
          let rPrev := lPrev - legMinVs p (r - 1) (s'' + 1)
          have hrPrev_lt : rPrev < q := by omega
          have hlPrev_decomp : lPrev = legMinVs p (r - 1) (s'' + 1) + rPrev := by omega
          rw [hlPrev_decomp] at hμPrev_eq; subst hμPrev_eq
          have hprev_lt : legMinVs p (r - 1) (s'' + 1) + rPrev <
              sizeVs p (r - 1) (s'' + 1) := by
            have hle := legMaxVs_le_sizeVs (p := p) (r := r - 1) (s := s'' + 1) hp (by omega)
            rw [← legMinVs_add_pow_eq_legMaxVs hp (by omega), hq_prev] at hle; omega
          rw [addHookBlock_hookDiagram hprev_lt] at hmid_eq; dsimp at hmid_eq
          have hmid_lt : legMinVs p (r - 1) (s'' + 1) + rPrev + q * a <
              sizeVs p (r - 1) (s'' + 1) + (q * (p - 1 - a)) + (q * a) := by omega
          have htop_orig := htop_eq
          rw [hmid_eq, addHookBlock_hookDiagram hmid_lt] at htop_eq
          have htop_lt_lhs : legMinVs p r (s'' + 2) + r₀ < sizeVs p r (s'' + 2) := by
            have hle := legMaxVs_le_sizeVs (p := p) (r := r) (s := s'' + 2) hp (by omega)
            rw [← legMinVs_add_pow_eq_legMaxVs hp (by omega), hq_def] at hle; omega
          have hleg_eq : legMinVs p r (s'' + 2) + r₀ =
              legMinVs p (r - 1) (s'' + 1) + rPrev + q * a + q * t :=
            ((hookDiagram_eq_iff htop_lt_lhs (by dsimp at *; omega)).mp htop_eq).2
          have hmin_step : legMinVs p r (s'' + 2) =
              legMinVs p (r - 1) (s'' + 1) + q * (p - 1) := by
            rw [legMinVs_def, legMinVs_def, hq_prev, hq_def]
            have h1 : (s'' + 1) + 1 ≤ (s'' + 1) * p := by nlinarith
            have h2 : (s'' + 2) + 1 ≤ (s'' + 2) * p := by nlinarith
            have h3 : 1 ≤ p := by omega
            zify [h1, h2, h3]; ring
          rw [hmin_step] at hleg_eq
          have hbal : q * (p - 1) + r₀ = q * (a + t) + rPrev := by linarith
          have hat : a + t = p - 1 := by
            have hdiv1 := congrArg (· / q) hbal
            rw [Nat.mul_add_div hq_pos, Nat.mul_add_div hq_pos,
              Nat.div_eq_of_lt hr₀', Nat.div_eq_of_lt hrPrev_lt] at hdiv1; omega
          have hr_eq : rPrev = r₀ := by rw [hat] at hbal; omega
          have ha_eq : p - 1 - a = t := by omega
          have ha_eq2 : a = p - 1 - t := by omega
          rw [hr_eq] at hprev hprev_lt hmid_eq
          have hr₀_prev : r₀ < p ^ ((r - 1) - (s'' + 1)) := by rwa [hq_prev]
          obtain ⟨⟨t₀, tsPrev⟩, hchPrev, huniqPrev⟩ := ih (by omega) (by omega) hr₀_prev hprev
          let tsFull : Fin (s'' + 2 - 1) → Fin p := fun m ↦
            if hm : m.1 = 0 then ⟨t, ht⟩ else tsPrev ⟨m.1 - 1, by omega⟩
          have hts_zero : tsFull ⟨0, by omega⟩ = ⟨t, ht⟩ := by simp [tsFull]
          have hts_tail : (fun m : Fin (s'' + 1 - 1) ↦ tsFull ⟨m.1 + 1, by omega⟩) = tsPrev := by
            ext m; simp [tsFull]
          have hmid_orig : addHookBlock
              (hookDiagram (sizeVs p (r - 1) (s'' + 1)) (legMinVs p (r - 1) (s'' + 1) + r₀))
              ⟨q * t, q * (p - 1 - t)⟩ = μMid := by
            rw [hmid_eq, addHookBlock_hookDiagram hprev_lt]; dsimp; rw [ha_eq, ha_eq2]
          refine ⟨⟨t₀, tsFull⟩, ?_, ?_⟩
          · dsimp only [buildChainVs]; rw [hq_def, hts_zero, hts_tail, hchPrev]
            dsimp only []; rw [hmid_orig, ← htop_orig]
          · rintro ⟨t₀', ts'⟩ hch'
            dsimp only [buildChainVs] at hch'; rw [hq_def] at hch'
            have hlen1 : (buildChainVs p (r - 1) (s'' + 1) r₀ t₀'
                (fun m ↦ ts' ⟨m.1 + 1, by omega⟩)).length = chainPrev.length := by
              have hvalid' := isValidBlockChainVs_buildChainVs (r := r - 1) (s := s'' + 1)
                hp (by omega) (by omega) hr₀_prev t₀' (fun m ↦ ts' ⟨m.1 + 1, by omega⟩)
              rw [hvalid'.length_eq, hprev.length_eq]
            obtain ⟨hprev_eq, htail_eq⟩ := List.append_inj hch' hlen1
            simp only [List.cons.injEq] at htail_eq
            have hprev_eq_param := huniqPrev ⟨t₀', fun m ↦ ts' ⟨m.1 + 1, by omega⟩⟩ hprev_eq
            let t' := (ts' ⟨0, by omega⟩).1
            have ht'_lt : t' < p := (ts' ⟨0, by omega⟩).2
            have hblocks' := add_two_blocks_vs (r₀ := r₀) (t := t') hp (by omega)
              (by omega : (s'' + 1) + 1 ≤ r) hr₀ ht'_lt
            have hblocks := add_two_blocks_vs (r₀ := r₀) (t := t) hp (by omega)
              (by omega : (s'' + 1) + 1 ≤ r) hr₀ ht
            have hmid'_eq : hookDiagram (sizeWs p r (s'' + 1))
                (legMinWs p r (s'' + 1) + r₀ + q * (p - 1 - t')) =
                hookDiagram (sizeWs p r (s'' + 1))
                (legMinWs p r (s'' + 1) + r₀ + q * (p - 1 - t)) := by
              have h1 := hblocks'.1.1; have h2 := hblocks.1.1
              rw [hq_def] at h1 h2; rw [← h1, htail_eq.1, ← hmid_orig, h2]
            have hpow_rs : p ^ (r - (s'' + 1)) = q * p := by
              have hexp : r - (s'' + 1) = (r - (s'' + 2)) + 1 := by omega
              conv_lhs => rw [hexp, pow_succ]
            have hqp : q * (p - 1) + q = q * p := mul_pred1_add_self (by omega) q
            have hle_ws := legMaxWs_le_sizeWs (p := p) (r := r) (s := s'' + 1) hp (by omega)
            rw [← legMinWs_add_pow_eq_legMaxWs hp (by omega) (by omega), hpow_rs] at hle_ws
            have hmul1 : q * (p - 1 - t') ≤ q * (p - 1) := Nat.mul_le_mul_left q (by omega)
            have hmul2 : q * (p - 1 - t) ≤ q * (p - 1) := Nat.mul_le_mul_left q (by omega)
            have hleg_mid := ((hookDiagram_eq_iff (by omega) (by omega)).mp hmid'_eq).2
            have hpt_eq : p - 1 - t' = p - 1 - t :=
              Nat.eq_of_mul_eq_mul_left hq_pos (Nat.add_left_cancel hleg_mid)
            have ht0_eq : t' = t := by omega
            have ht0_eq_prev : t₀' = t₀ := congrArg Prod.fst hprev_eq_param
            have hts_succ : (fun m : Fin (s'' + 1 - 1) ↦ ts' ⟨m.1 + 1, by omega⟩) = tsPrev :=
              congrArg Prod.snd hprev_eq_param
            ext : 1
            · exact ht0_eq_prev
            · funext m; dsimp only []
              by_cases hm : m.1 = 0
              · have hm0 : m = ⟨0, by omega⟩ := Fin.ext hm
                rw [hm0, hts_zero]; exact Fin.ext ht0_eq
              · have hprev_m := congrFun hts_succ ⟨m.1 - 1, by omega⟩
                have hm_eq : (⟨m.1 - 1 + 1, by omega⟩ : Fin (s'' + 2 - 1)) = m :=
                  Fin.ext (by simp; omega)
                dsimp only [] at hprev_m; rw [hm_eq] at hprev_m
                simp only [tsFull, hm, ↓reduceDIte]; exact hprev_m

/-- Equivalence between `Fin (p - 1) × (Fin (s - 1) → Fin p)` and `SYTpGr p r μ` for any
$\mu \in V^r_s$ ($1 \le s \le r$). -/
noncomputable def sytpVsParamEquiv {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (hs : 1 ≤ s) (hsr : s ≤ r) {μ : YoungDiagram} (hμ : μ ∈ stratumVs p r s) :
    (Fin (p - 1) × (Fin (s - 1) → Fin p)) ≃ SYTpGr p r μ := by
  have hr₀_lt : (μ.colLen 0 - 1) - legMinVs p r s < p ^ (r - s) := by
    rcases mem_stratumVs_iff.mp hμ with ⟨l, ⟨hl1, hl2⟩, rfl⟩
    have hlt_sz : l < sizeVs p r s := lt_of_lt_of_le hl2 (legMaxVs_le_sizeVs hp hs)
    rw [← legMinVs_add_pow_eq_legMaxVs hp hs] at hl2
    rw [colLen_hookDiagram_zero hlt_sz]
    omega
  have hμ_decomp : hookDiagram (sizeVs p r s)
      (legMinVs p r s + ((μ.colLen 0 - 1) - legMinVs p r s)) = μ := by
    rcases mem_stratumVs_iff.mp hμ with ⟨l, ⟨hl1, hl2⟩, rfl⟩
    have hlt_sz : l < sizeVs p r s := lt_of_lt_of_le hl2 (legMaxVs_le_sizeVs hp hs)
    rw [colLen_hookDiagram_zero hlt_sz]
    congr 1
    omega
  let r₀ := (μ.colLen 0 - 1) - legMinVs p r s
  let toTableau : Fin (p - 1) × (Fin (s - 1) → Fin p) → SYTpGr p r μ := fun param ↦
    { chain := buildChainVs p r s r₀ param.1 param.2
      entry := chainCellEntry (buildChainVs p r s r₀ param.1 param.2) μ
      validChain := Or.inr ⟨s, Finset.mem_Icc.mpr ⟨hs, hsr⟩, by
        rw [← hμ_decomp]
        exact isValidBlockChainVs_buildChainVs hp hs hsr hr₀_lt param.1 param.2⟩
      entry_eq := fun _ ↦ rfl }
  refine Equiv.ofBijective toTableau ⟨?_, ?_⟩
  · intro p₁ p₂ heq
    have hch : buildChainVs p r s r₀ p₁.1 p₁.2 = buildChainVs p r s r₀ p₂.1 p₂.2 :=
      congrArg SYTpGr.chain heq
    have hv := isValidBlockChainVs_buildChainVs hp hs hsr hr₀_lt p₂.1 p₂.2
    obtain ⟨_, _, huniq⟩ := existsUnique_param_of_isValidBlockChainVs hp hs hsr hr₀_lt hv
    exact (huniq p₁ hch).trans (huniq p₂ rfl).symm
  · intro T
    let ch := T.chain
    have hvalid : IsValidBlockChainGr p r μ ch := T.validChain
    rcases hvalid with ⟨h0, _⟩ | ⟨s', hs', hvs'⟩
    · exfalso
      exact Finset.disjoint_left.mp (disjoint_stratumV0_stratumVs hodd hp hs) h0 hμ
    · rw [Finset.mem_Icc] at hs'
      have hs_eq : s' = s := by
        by_contra hne
        have hdisj := pairwiseDisjoint_stratumVs (r := r) hp
          (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hs'))
          (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hs, hsr⟩)) hne
        exact Finset.disjoint_left.mp hdisj hvs'.mem_stratumVs hμ
      subst s'
      rw [← hμ_decomp] at hvs'
      obtain ⟨param, hparam, _⟩ :=
        existsUnique_param_of_isValidBlockChainVs hp hs hsr hr₀_lt hvs'
      exact ⟨param, SYTpGr.ext_chain hparam⟩

/-- Reduced shape $\mu_{\mathrm{prev}} \in V^{r - 1}_s$ obtained from $\mu \in W^r_s$
($1 \le s \le r - 1$) by removing the top hook block (Section 3.1 lines 347–348 and 396–398). -/
def sytpWsPrevShape (p r s : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  let q := p ^ (r - s - 1)
  let r₀ := ((μ.colLen 0 - 1) - legMinWs p r s) % q
  hookDiagram (sizeVs p (r - 1) s) (legMinVs p (r - 1) s + r₀)

theorem sytpWsPrevShape_mem_stratumVs {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s) (hsr : s + 1 ≤ r)
    (μ : YoungDiagram) :
    sytpWsPrevShape p r s μ ∈ stratumVs p (r - 1) s := by
  have hq : p ^ ((r - 1) - s) = p ^ (r - s - 1) := by congr 1; omega
  have hq_pos : 0 < p ^ (r - s - 1) := pow_pos (by omega) _
  rw [sytpWsPrevShape, mem_stratumVs_iff]
  refine ⟨legMinVs p (r - 1) s + ((μ.colLen 0 - 1) - legMinWs p r s) % (p ^ (r - s - 1)),
    ⟨Nat.le_add_right _ _, ?_⟩, rfl⟩
  rw [← legMinVs_add_pow_eq_legMaxVs hp hs, hq]
  exact Nat.add_lt_add_left (Nat.mod_lt _ hq_pos) _

private theorem sytpWsPrevShape_add_top {p r s : ℕ} (hp : 3 ≤ p) (hs : 1 ≤ s)
    (hsr : s + 1 ≤ r) {μ : YoungDiagram} (hμ : μ ∈ stratumWs p r s) :
    ∃ a < p, addHookBlock (sytpWsPrevShape p r s μ)
      ⟨p ^ (r - s - 1) * (p - 1 - a), p ^ (r - s - 1) * a⟩ = μ := by
  let q := p ^ (r - s - 1)
  have hq_def : p ^ (r - s - 1) = q := rfl
  have hq_pos : 0 < q := pow_pos (by omega) _
  have hq_prev : p ^ ((r - 1) - s) = q := by rw [← hq_def]; congr 1; omega
  have hmin_eq : legMinVs p (r - 1) s = legMinWs p r s := by
    rw [legMinVs_def, legMinWs_def, hq_prev]
  rcases mem_stratumWs_iff.mp hμ with ⟨l, ⟨hl_min, hl_max⟩, hμ_eq⟩
  have hl_lt_sz : l < sizeWs p r s := lt_of_lt_of_le hl_max (legMaxWs_le_sizeWs hp hs)
  have hcol : μ.colLen 0 - 1 = l := by rw [← hμ_eq, colLen_hookDiagram_zero hl_lt_sz]; omega
  let u := l - legMinWs p r s
  have hu_lt : u < q * p := by
    rw [← legMinWs_add_pow_eq_legMaxWs hp hs hsr] at hl_max
    have hpow : p ^ (r - s) = q * p := by
      have hexp : r - s = (r - s - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
    dsimp [u]; omega
  let a := u / q
  refine ⟨a, Nat.div_lt_of_lt_mul hu_lt, ?_⟩
  have hprev_lt : legMinVs p (r - 1) s + u % q < sizeVs p (r - 1) s := by
    have hle := legMaxVs_le_sizeVs (p := p) (r := r - 1) (s := s) hp hs
    rw [← legMinVs_add_pow_eq_legMaxVs hp hs, hq_prev] at hle
    have := Nat.mod_lt u hq_pos; omega
  have hprev_eq : sytpWsPrevShape p r s μ =
      hookDiagram (sizeVs p (r - 1) s) (legMinVs p (r - 1) s + u % q) := by
    simp [sytpWsPrevShape, hcol, u, q]
  rw [hprev_eq, addHookBlock_hookDiagram hprev_lt, ← hμ_eq]; dsimp only []; rw [hq_def]; congr 1
  · rw [sizeVs_def, sizeWs_def, hq_prev, hq_def]
    have h1 : 2 * s + 1 ≤ 2 * s * p := by nlinarith
    have h2 : 2 * (s + 1) ≤ (2 * s + 1) * p := by nlinarith
    have h3 : a ≤ p - 1 := by have := Nat.div_lt_of_lt_mul hu_lt; omega
    have h4 : 1 ≤ p := by omega
    zify [h1, h2, h3, h4]; ring
  · rw [hmin_eq]; have hdivmod := Nat.div_add_mod u q; dsimp [a]; omega

/-- Bijection between `SYTpGr p (r - 1) (sytpWsPrevShape p r s μ)` and `SYTpSGr p r μ` for
$\mu \in W^r_s$ ($1 \le s \le r - 1$). -/
noncomputable def sytpWsReduceEquiv {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (hs : 1 ≤ s) (hsr : s + 1 ≤ r) {μ : YoungDiagram} (hμ : μ ∈ stratumWs p r s) :
    SYTpGr p (r - 1) (sytpWsPrevShape p r s μ) ≃ SYTpSGr p r μ := by
  let fwd : SYTpGr p (r - 1) (sytpWsPrevShape p r s μ) → SYTpSGr p r μ := fun T ↦
    { chain := T.chain ++ [μ]
      entry := chainCellEntry (T.chain ++ [μ]) μ
      validChain := Or.inr ⟨s, Finset.mem_Icc.mpr ⟨hs, by omega⟩, by
        obtain ⟨a, ha_lt, hadd_top⟩ := sytpWsPrevShape_add_top hp hs hsr hμ
        refine ⟨hs, hsr, hμ, T.chain, sytpWsPrevShape p r s μ, a, ha_lt, ?_, hadd_top.symm, rfl⟩
        have hmem_prev := sytpWsPrevShape_mem_stratumVs hp hs hsr μ
        rcases T.validChain with ⟨h0, _⟩ | ⟨s', hs', hvs'⟩
        · exfalso
          exact Finset.disjoint_left.mp (disjoint_stratumV0_stratumVs hodd hp hs) h0 hmem_prev
        · rw [Finset.mem_Icc] at hs'
          have hs_eq : s' = s := by
            by_contra hne
            have hdisj := pairwiseDisjoint_stratumVs (r := r - 1) hp
              (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hs'))
              (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hs, by omega⟩)) hne
            exact Finset.disjoint_left.mp hdisj hvs'.mem_stratumVs hmem_prev
          subst s'; exact hvs'⟩
      entry_eq := fun _ ↦ rfl }
  refine Equiv.ofBijective fwd ⟨fun T₁ T₂ heq ↦
    SYTpGr.ext_chain (List.append_cancel_right (congrArg SYTpSGr.chain heq)), ?_⟩
  intro T
  let q := p ^ (r - s - 1)
  have hq_def : p ^ (r - s - 1) = q := rfl
  have hq_prev : p ^ ((r - 1) - s) = q := by rw [← hq_def]; congr 1; omega
  have hmin_eq : legMinVs p (r - 1) s = legMinWs p r s := by
    rw [legMinVs_def, legMinWs_def, hq_prev]
  rcases mem_stratumWs_iff.mp hμ with ⟨l, ⟨hl_min, hl_max⟩, hμ_eq⟩
  have hl_lt_sz : l < sizeWs p r s := lt_of_lt_of_le hl_max (legMaxWs_le_sizeWs hp hs)
  have hcol : μ.colLen 0 - 1 = l := by rw [← hμ_eq, colLen_hookDiagram_zero hl_lt_sz]; omega
  rcases T.validChain with ⟨h0, _⟩ | ⟨s', hs', hws'⟩
  · exfalso; exact Finset.disjoint_left.mp (disjoint_stratumW0_stratumWs hodd hp hs) h0 hμ
  · rw [Finset.mem_Icc] at hs'
    have hs_eq : s' = s := by
      by_contra hne
      have hdisj := pairwiseDisjoint_stratumWs (r := r) hp
        (Finset.mem_coe.mpr (Finset.mem_Icc.mpr hs'))
        (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hs, by omega⟩)) hne
      exact Finset.disjoint_left.mp hdisj hws'.2.2.1 hμ
    subst s'
    rcases hws' with ⟨_, _, _, chainPrev, μPrev, a', _, hvsPrev, hμ_add, hch_eq⟩
    rw [hq_def] at hμ_add
    rcases mem_stratumVs_iff.mp hvsPrev.mem_stratumVs with ⟨lPrev, ⟨hlPrev_min, hlPrev_max⟩, hpEq⟩
    rw [← legMinVs_add_pow_eq_legMaxVs hp hs, hq_prev] at hlPrev_max
    let rPrev := lPrev - legMinVs p (r - 1) s
    have hrPrev_lt : rPrev < q := by omega
    have hlPrev_decomp : lPrev = legMinVs p (r - 1) s + rPrev := by omega
    have hlPrev_lt_sz : lPrev < sizeVs p (r - 1) s := by
      have hle := legMaxVs_le_sizeVs (p := p) (r := r - 1) (s := s) hp hs
      rw [← legMinVs_add_pow_eq_legMaxVs hp hs, hq_prev] at hle; omega
    rw [← hpEq, addHookBlock_hookDiagram hlPrev_lt_sz, ← hμ_eq] at hμ_add
    have hleg_eq : l = lPrev + q * a' :=
      ((hookDiagram_eq_iff hl_lt_sz (by dsimp at *; omega)).mp hμ_add).2
    rw [hlPrev_decomp, hmin_eq] at hleg_eq
    have hu_eq : l - legMinWs p r s = q * a' + rPrev := by omega
    have hrPrev_eq : rPrev = (l - legMinWs p r s) % q := by
      rw [hu_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrPrev_lt]
    have hμPrev_target : μPrev = sytpWsPrevShape p r s μ := by
      rw [← hpEq, hlPrev_decomp, hrPrev_eq]; simp [sytpWsPrevShape, hcol, q]
    subst hμPrev_target
    exact ⟨⟨chainPrev, chainCellEntry chainPrev _, Or.inr ⟨s, Finset.mem_Icc.mpr ⟨hs, by omega⟩,
      hvsPrev⟩, fun _ ↦ rfl⟩, SYTpSGr.ext_chain hch_eq.symm⟩

@[simp]
private theorem decide_mem_hookDiagram {k i r c : ℕ} (hi : i < k) :
    decide ((r, c) ∈ hookDiagram k i) = decide ((r = 0 ∧ c < k - i) ∨ (r ≤ i ∧ c = 0)) :=
  decide_eq_decide.mpr (mem_hookDiagram_iff hi)

/-- Concrete verification of Example 3.3 (`Paper2rsl.tex`, lines 270–289): adding $B_{2 - t, t}$
($0 \le t \le 2$) to the base tableau $\lambda(3, 1) \in V^1_1$ with row $0$ `[1, 1]` and row $1$
`[2]` yields valid $\mathrm{SYT}_3$ tableaux in $W^2_1$ with the exact depicted cell entries. -/
def example33Tableau (t : Fin 3) : SYTpSGr 3 2 (hookDiagram 5 (1 + t.1)) where
  chain := [hookDiagram 2 0, hookDiagram 3 1, hookDiagram 5 (1 + t.1)]
  entry := chainCellEntry [hookDiagram 2 0, hookDiagram 3 1, hookDiagram 5 (1 + t.1)]
    (hookDiagram 5 (1 + t.1))
  validChain := by
    right; refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, le_rfl, by decide, ?_,
      [hookDiagram 2 0, hookDiagram 3 1], hookDiagram 3 1, t.1, t.2, ?_, ?_, rfl⟩
    · rw [mem_stratumWs_iff]; refine ⟨1 + t.1, ⟨by rw [legMinWs_def]; omega,
        by rw [legMaxWs_def]; have := t.2; omega⟩, by rw [sizeWs_def]; rfl⟩
    · refine ⟨?_, 0, by decide, 0, by decide, by simp, rfl⟩
      rw [mem_stratumVs_iff]; refine ⟨1, ⟨by rw [legMinVs_def]; decide,
        by rw [legMaxVs_def]; decide⟩, by rw [sizeVs_def]; rfl⟩
    · simpa using (example_addHookBlock_three_one t.1 (by omega)).symm
  entry_eq _ := rfl

theorem example_3_3_stratumWs_entries :
    (List.map (example33Tableau 0).entry [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)] =
      [1, 1, 3, 3, 2]) ∧
    (List.map (example33Tableau 1).entry [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)] =
      [1, 1, 3, 2, 3]) ∧
    (List.map (example33Tableau 2).entry [(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)] =
      [1, 1, 2, 3, 3]) := by
  simp [example33Tableau, chainCellEntry, mem_hookDiagram_iff, List.findIdx_cons]

/-! ### Part 4: Definition 3.2 Block-Type Numbering and Section 3.1 Integer Assignment -/

/-- Definition 3.2 (`\label{Definition pob}`, lines 291–299): positive integer assigned to the
hook block type $B_{p^k(p - 1 - t), p^k t}$ ($0 \le t \le p - 1$) of size $p^k(p - 1)$. -/
def blockTypeNumber (p _k t : ℕ) : ℕ :=
  let h := (p - 1) / 2
  if t ≤ h then 2 * (h - t) + 1 else 2 * (t - h)

theorem blockTypeNumber_def (p k t : ℕ) :
    blockTypeNumber p k t =
      if t ≤ (p - 1) / 2 then 2 * ((p - 1) / 2 - t) + 1 else 2 * (t - (p - 1) / 2) := by rfl

/-- First branch of Definition 3.2 (`Paper2rsl.tex`, line 294):
$B_{p^k((p - 1)/2 + m),\; p^k((p - 1)/2 - m)}$ ($0 \le m \le (p - 1)/2$) is numbered $2m + 1$. -/
theorem blockTypeNumber_sub_mid (p k m : ℕ) (hm : m ≤ (p - 1) / 2) :
    blockTypeNumber p k ((p - 1) / 2 - m) = 2 * m + 1 := by
  rw [blockTypeNumber_def]; have hle : (p - 1) / 2 - m ≤ (p - 1) / 2 := Nat.sub_le _ _
  simp only [hle, ↓reduceIte]; omega

/-- Second branch of Definition 3.2 (`Paper2rsl.tex`, line 296):
$B_{p^k((p - 1)/2 - m),\; p^k((p - 1)/2 + m)}$ ($1 \le m \le (p - 1)/2$) is numbered $2m$. -/
theorem blockTypeNumber_add_mid (p k m : ℕ) (hm : 1 ≤ m) :
    blockTypeNumber p k ((p - 1) / 2 + m) = 2 * m := by
  rw [blockTypeNumber_def]; have hnot : ¬ ((p - 1) / 2 + m ≤ (p - 1) / 2) := by omega
  simp only [hnot, ↓reduceIte]; omega

theorem blockTypeNumber_bounds {p : ℕ} (hodd : Odd p) (k : ℕ) {t : ℕ} (ht : t < p) :
    1 ≤ blockTypeNumber p k t ∧ blockTypeNumber p k t ≤ p := by
  rw [blockTypeNumber_def]; rcases hodd with ⟨q, hq⟩; split_ifs <;> omega

/-- Zero-based bijection `Fin p ≃ Fin p` induced by `blockTypeNumber` (`t ↦ i - 1`). -/
noncomputable def blockTypeNumberEquiv (p k : ℕ) (hodd : Odd p) : Fin p ≃ Fin p := by
  let f : Fin p → Fin p := fun t ↦
    ⟨blockTypeNumber p k t.1 - 1, by have hb := blockTypeNumber_bounds hodd k t.2; omega⟩
  refine Equiv.ofBijective f ((Finite.injective_iff_bijective (f := f)).mp ?_)
  intro t₁ t₂ h
  have hv : blockTypeNumber p k t₁.1 - 1 = blockTypeNumber p k t₂.1 - 1 := congrArg Fin.val h
  have hb₁ := blockTypeNumber_bounds hodd k t₁.2; have hb₂ := blockTypeNumber_bounds hodd k t₂.2
  have heq : blockTypeNumber p k t₁.1 = blockTypeNumber p k t₂.1 := by omega
  rw [blockTypeNumber_def, blockTypeNumber_def] at heq; rcases hodd with ⟨q, hq⟩
  ext; split_ifs at heq <;> omega

/-- Case (a) Step 3 base-path numbering (`Paper2rsl.tex`, lines 328–330) on
$\lambda(2p - 3, p - 2) \hookleftarrow \lambda(p - 1, t_0)$ ($0 \le t_0 \le p - 2$). -/
def caseABaseNumber (p t₀ : ℕ) : ℕ :=
  if t₀ < (p - 1) / 2 then 2 * t₀ + 1 else 2 * (p - 1 - t₀)

theorem caseABaseNumber_lt_mid (p t₀ : ℕ) (ht₀ : t₀ < (p - 1) / 2) :
    caseABaseNumber p t₀ = 2 * t₀ + 1 := by simp [caseABaseNumber, ht₀]

theorem caseABaseNumber_conj {p : ℕ} (hodd : Odd p) {t₀ : ℕ} (ht₀ : t₀ < (p - 1) / 2) :
    caseABaseNumber p (p - 2 - t₀) = 2 * (t₀ + 1) := by
  rw [caseABaseNumber]; rcases hodd with ⟨q, hq⟩
  have hnot : ¬ (p - 2 - t₀ < (p - 1) / 2) := by omega
  simp only [hnot, ↓reduceIte]; omega

theorem caseABaseNumber_bounds {p : ℕ} (hodd : Odd p) {t₀ : ℕ} (ht₀ : t₀ < p - 1) :
    1 ≤ caseABaseNumber p t₀ ∧ caseABaseNumber p t₀ ≤ p - 1 := by
  rw [caseABaseNumber]; rcases hodd with ⟨q, hq⟩; split_ifs <;> omega

/-- Zero-based bijection `Fin (p - 1) ≃ Fin (p - 1)` induced by `caseABaseNumber`. -/
noncomputable def caseABaseEquiv (p : ℕ) (hodd : Odd p) : Fin (p - 1) ≃ Fin (p - 1) := by
  let f : Fin (p - 1) → Fin (p - 1) := fun t₀ ↦
    ⟨caseABaseNumber p t₀.1 - 1, by have hb := caseABaseNumber_bounds hodd t₀.2; omega⟩
  refine Equiv.ofBijective f ((Finite.injective_iff_bijective (f := f)).mp ?_)
  intro t₁ t₂ h
  have hv : caseABaseNumber p t₁.1 - 1 = caseABaseNumber p t₂.1 - 1 := congrArg Fin.val h
  have hb₁ := caseABaseNumber_bounds hodd t₁.2; have hb₂ := caseABaseNumber_bounds hodd t₂.2
  have heq : caseABaseNumber p t₁.1 = caseABaseNumber p t₂.1 := by omega
  rw [caseABaseNumber, caseABaseNumber] at heq; rcases hodd with ⟨q, hq⟩
  ext; split_ifs at heq <;> omega

/-- Little-endian base-$p$ evaluation $\sum_{m = 0}^{n - 1} p^m d_m < p^n$. -/
def basePEval (p : ℕ) : (n : ℕ) → (Fin n → Fin p) → Fin (p ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, ds =>
      ⟨(ds 0).1 + p * (basePEval p n (fun m ↦ ds m.succ)).1, by
        have h0 := (ds 0).2; have htail := (basePEval p n (fun m ↦ ds m.succ)).2
        rw [pow_succ']; nlinarith⟩

theorem basePEval_val (p : ℕ) :
    ∀ (n : ℕ) (ds : Fin n → Fin p),
      (basePEval p n ds).1 = ∑ m : Fin n, p ^ m.1 * (ds m).1
  | 0, _ => by simp [basePEval]
  | n + 1, ds => by
      dsimp only [basePEval]; rw [basePEval_val p n (fun m ↦ ds m.succ), Fin.sum_univ_succ]
      simp [Finset.mul_sum, pow_succ', mul_assoc]

theorem basePEval_bijective {p : ℕ} (hp : 0 < p) (n : ℕ) :
    Function.Bijective (basePEval p n) := by
  refine (Fintype.bijective_iff_injective_and_card (basePEval p n)).mpr ⟨?_, by simp⟩
  induction n with
  | zero => intro f g _; ext x; exact Fin.elim0 x
  | succ n ih =>
      intro f g h
      have hv : (f 0).1 + p * (basePEval p n (fun m ↦ f m.succ)).1 =
          (g 0).1 + p * (basePEval p n (fun m ↦ g m.succ)).1 := congrArg Fin.val h
      have hf0 : (f 0).1 = (g 0).1 := by
        have hmod := congrArg (· % p) hv
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).2,
          Nat.mod_eq_of_lt (g 0).2] using hmod
      rw [hf0] at hv
      have htail := ih (Fin.ext (Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel hv)))
      funext m; exact Fin.cases (Fin.ext hf0) (fun k ↦ congrFun htail k) m

/-- Case (a) Step 4 $1$-based formula (`Paper2rsl.tex`, lines 342–345 & Example 3.5):
$j = 1 + \sum_{m = 0}^{r - 2} p^m (i_{m + 1} - 1) + p^{r - 1} (i_r - 1)$. -/
def caseAIndex (p r : ℕ) (iSeq : Fin (r - 1) → ℕ) (iBase : ℕ) : ℕ :=
  1 + (∑ m : Fin (r - 1), p ^ m.1 * (iSeq m - 1)) + p ^ (r - 1) * (iBase - 1)

/-- Case (b) Step 4 $1$-based formula (`Paper2rsl.tex`, lines 388–391):
for $s = 1$, $j' + 1$; for $s > 1$,
$1 + j' + p^{s - 2}(p - 1)(i_1 - 1) + \sum_{n = 1}^{s - 2} p^{n - 1}(p - 1)(i_{n + 1} - 1)$. -/
def caseBIndex (p s : ℕ) (jPrime : ℕ) (iSeq : Fin (s - 1) → ℕ) : ℕ :=
  if hs : 1 < s then
    1 + jPrime + p ^ (s - 2) * (p - 1) * (iSeq ⟨0, by omega⟩ - 1) +
      ∑ n : Fin (s - 2), p ^ n.1 * (p - 1) * (iSeq ⟨n.1 + 1, by omega⟩ - 1)
  else jPrime + 1

private def rotateLeftEquiv (p n : ℕ) : (Fin n → Fin p) ≃ (Fin n → Fin p) where
  toFun ds := fun k ↦ if hk : k.1 + 1 < n then ds ⟨k.1 + 1, hk⟩ else ds ⟨0, by omega⟩
  invFun ds := fun m ↦ if hm : m.1 = 0 then ds ⟨n - 1, by omega⟩ else ds ⟨m.1 - 1, by omega⟩
  left_inv ds := by
    ext m; by_cases hm : m.1 = 0
    · have hlt : ¬ (n - 1 + 1 < n) := by omega
      simp only [hm, ↓reduceDIte, hlt]
      exact congrArg Fin.val (congrArg ds (Fin.ext (by simp; omega)))
    · have hlt : m.1 - 1 + 1 < n := by omega
      simp only [hm, ↓reduceDIte, hlt]
      exact congrArg Fin.val (congrArg ds (Fin.ext (by simp; omega)))
  right_inv ds := by
    ext k; by_cases hk : k.1 + 1 < n
    · have hne : k.1 + 1 ≠ 0 := by omega
      simp only [hk, ↓reduceDIte, hne]; exact congrArg Fin.val (congrArg ds (Fin.ext (by simp)))
    · simp only [hk, ↓reduceDIte]; exact congrArg Fin.val (congrArg ds (Fin.ext (by simp; omega)))

private theorem caseBIndex_eq_mixedRadix {p : ℕ} :
    ∀ {s : ℕ} (_ : 1 ≤ s) (jPrime : Fin (p - 1)) (ds : Fin (s - 1) → Fin p),
      caseBIndex p s jPrime.1 (fun m ↦ (ds m).1 + 1) =
        1 + (jPrime.1 + (p - 1) * (basePEval p (s - 1) (rotateLeftEquiv p (s - 1) ds)).1)
  | 0, hs, _, _ => by omega
  | 1, _, _, _ => by simp [caseBIndex, basePEval]; omega
  | k + 2, _, jPrime, ds => by
      have hs1 : 1 < k + 2 := by omega
      have hsum : (∑ m : Fin (k + 1), p ^ m.1 * (rotateLeftEquiv p (k + 1) ds m).1) =
          (∑ n : Fin k, p ^ n.1 * (ds ⟨n.1 + 1, by omega⟩).1) + p ^ k * (ds ⟨0, by omega⟩).1 := by
        rw [Fin.sum_univ_castSucc]; congr 1
        · refine Finset.sum_congr rfl (fun n _ ↦ ?_)
          have hlt : n.1 + 1 < k + 1 := by omega
          simp only [Fin.val_castSucc, rotateLeftEquiv, Equiv.coe_fn_mk, hlt, ↓reduceDIte]
        · have hnot : ¬ (k + 1 < k + 1) := by omega
          simp only [Fin.val_last, rotateLeftEquiv, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
      simp only [caseBIndex, hs1, ↓reduceDIte, Nat.add_sub_cancel]
      change 1 + jPrime.1 + p ^ k * (p - 1) * (ds ⟨0, by omega⟩).1 +
          (∑ n : Fin k, p ^ n.1 * (p - 1) * (ds ⟨n.1 + 1, by omega⟩).1) =
        1 + (jPrime.1 + (p - 1) * (basePEval p (k + 1) (rotateLeftEquiv p (k + 1) ds)).1)
      rw [basePEval_val, hsum, mul_add, Finset.mul_sum]
      have hcomm : (∑ n : Fin k, (p - 1) * (p ^ n.1 * (ds ⟨n.1 + 1, by omega⟩).1)) =
          ∑ n : Fin k, p ^ n.1 * (p - 1) * (ds ⟨n.1 + 1, by omega⟩).1 :=
        Finset.sum_congr rfl (fun _ _ ↦ by ring)
      have hmul_pk : (p - 1) * (p ^ k * (ds ⟨0, by omega⟩).1) =
          p ^ k * (p - 1) * (ds ⟨0, by omega⟩).1 := by ring
      rw [hcomm, hmul_pk]; omega

private noncomputable def combineCaseAEquiv {p : ℕ} (hp : 3 ≤ p) (s : ℕ) :
    (Fin (p - 1) × Fin (p ^ (s - 1))) ≃ Fin (p ^ (s - 1) * (p - 1)) := by
  let f : Fin (p - 1) × Fin (p ^ (s - 1)) → Fin (p ^ (s - 1) * (p - 1)) :=
    fun bd ↦ ⟨bd.2.1 + p ^ (s - 1) * bd.1.1, by nlinarith [bd.2.2, bd.1.2]⟩
  refine Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, by simp [mul_comm]⟩)
  intro ⟨b₁, d₁⟩ ⟨b₂, d₂⟩ h
  have hpow_pos : 0 < p ^ (s - 1) := pow_pos (by omega) _
  have hv : d₁.1 + p ^ (s - 1) * b₁.1 = d₂.1 + p ^ (s - 1) * b₂.1 := congrArg Fin.val h
  have hd : d₁.1 = d₂.1 := by
    have hmod := congrArg (· % p ^ (s - 1)) hv
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d₁.2, Nat.mod_eq_of_lt d₂.2] using hmod
  rw [hd] at hv
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left hpow_pos (Nat.add_left_cancel hv)))
    (Fin.ext hd)

private noncomputable def combineCaseBEquiv {p : ℕ} (hp : 3 ≤ p) (s : ℕ) :
    (Fin (p - 1) × Fin (p ^ (s - 1))) ≃ Fin (p ^ (s - 1) * (p - 1)) := by
  let f : Fin (p - 1) × Fin (p ^ (s - 1)) → Fin (p ^ (s - 1) * (p - 1)) :=
    fun jd ↦ ⟨jd.1.1 + (p - 1) * jd.2.1, by nlinarith [jd.1.2, jd.2.2]⟩
  refine Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, by simp [mul_comm]⟩)
  intro ⟨j₁, d₁⟩ ⟨j₂, d₂⟩ h
  have hp1_pos : 0 < p - 1 := by omega
  have hv : j₁.1 + (p - 1) * d₁.1 = j₂.1 + (p - 1) * d₂.1 := congrArg Fin.val h
  have hj : j₁.1 = j₂.1 := by
    have hmod := congrArg (· % (p - 1)) hv
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] using hmod
  rw [hj] at hv
  exact Prod.ext (Fin.ext hj)
    (Fin.ext (Nat.eq_of_mul_eq_mul_left hp1_pos (Nat.add_left_cancel hv)))

/-- Zero-based bijection `Fin (p - 1) × (Fin (s - 1) → Fin p) ≃ Fin (p ^ (s - 1) * (p - 1))`
implementing Section 3.1 Case (a) (when $s = r$) and Case (b) (when $1 \le s < r$). -/
noncomputable def paramToFinDimEquiv {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r s : ℕ)
    (_hs : 1 ≤ s) (_hsr : s ≤ r) :
    (Fin (p - 1) × (Fin (s - 1) → Fin p)) ≃ Fin (p ^ (s - 1) * (p - 1)) :=
  if s = r then
    (Equiv.prodCongr (caseABaseEquiv p hodd)
      ((Equiv.piCongrRight (fun _ ↦ blockTypeNumberEquiv p 0 hodd)).trans
        (Equiv.ofBijective (basePEval p (s - 1))
          (basePEval_bijective (by omega) (s - 1))))).trans
      (combineCaseAEquiv hp s)
  else
    (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.piCongrRight (fun _ ↦ blockTypeNumberEquiv p (r - s) hodd)).trans
        ((rotateLeftEquiv p (s - 1)).trans
          (Equiv.ofBijective (basePEval p (s - 1))
            (basePEval_bijective (by omega) (s - 1)))))).trans
      (combineCaseBEquiv hp s)

/-- Agreement of `paramToFinDimEquiv` at $s = r$ with the Case (a) Step 4 formula `caseAIndex`. -/
theorem paramToFinDimEquiv_eq_caseAIndex {p r : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (hr : 1 ≤ r)
    (t₀ : Fin (p - 1)) (ts : Fin (r - 1) → Fin p) :
    (paramToFinDimEquiv hodd hp r r hr le_rfl (t₀, ts)).1 + 1 =
      caseAIndex p r (fun m ↦ blockTypeNumber p 0 (ts m).1) (caseABaseNumber p t₀.1) := by
  simp only [paramToFinDimEquiv, ↓reduceIte, combineCaseAEquiv, caseABaseEquiv,
    blockTypeNumberEquiv, caseAIndex, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.ofBijective_apply, Equiv.piCongrRight_apply, Pi.map_apply, basePEval_val]
  omega

/-- Agreement of `paramToFinDimEquiv` at $1 \le s < r$ with the Case (b) Step 4 formula
`caseBIndex`. -/
theorem paramToFinDimEquiv_eq_caseBIndex {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (hs : 1 ≤ s) (hlt : s < r) (t₀ : Fin (p - 1)) (ts : Fin (s - 1) → Fin p) :
    (paramToFinDimEquiv hodd hp r s hs (le_of_lt hlt) (t₀, ts)).1 + 1 =
      caseBIndex p s t₀.1 (fun m ↦ blockTypeNumber p (r - s) (ts m).1) := by
  have hne : s ≠ r := ne_of_lt hlt
  have hconv := caseBIndex_eq_mixedRadix (p := p) hs t₀
    (fun m ↦ blockTypeNumberEquiv p (r - s) hodd (ts m))
  have hblk : (fun m : Fin (s - 1) ↦
      (blockTypeNumberEquiv p (r - s) hodd (ts m)).1 + 1) =
      (fun m : Fin (s - 1) ↦ blockTypeNumber p (r - s) (ts m).1) := by
    ext m; have hb := blockTypeNumber_bounds hodd (r - s) (ts m).2
    dsimp [blockTypeNumberEquiv]; omega
  have hpi : (Equiv.piCongrRight fun _ : Fin (s - 1) ↦ blockTypeNumberEquiv p (r - s) hodd) ts =
      fun m ↦ blockTypeNumberEquiv p (r - s) hodd (ts m) := by ext m; simp
  rw [hblk] at hconv; rw [hconv]
  simp only [paramToFinDimEquiv, hne, ↓reduceIte, combineCaseBEquiv, Equiv.trans_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.ofBijective_apply, hpi]
  omega

/-- Explicit `Finset` $V^r_0 \cup \bigcup_{s = 1}^r V^r_s$ of hook shapes admitting standard
$p$-Young tableaux for $G_r$ at level $r$. -/
def sytpShapesGr (p r : ℕ) : Finset YoungDiagram :=
  stratumV0 p r ∪ (Finset.Icc 1 r).biUnion (stratumVs p r)

/-- Explicit `Finset` $W^r_0 \cup \bigcup_{s = 1}^{r - 1} W^r_s$ of hook shapes admitting
standard $p$-Young tableaux for $SG_r$ at level $r$. -/
def sytpShapesSGr (p r : ℕ) : Finset YoungDiagram :=
  stratumW0 p r ∪ (Finset.Icc 1 (r - 1)).biUnion (stratumWs p r)

theorem sytpShapesGr_def (p r : ℕ) :
    sytpShapesGr p r = stratumV0 p r ∪ (Finset.Icc 1 r).biUnion (stratumVs p r) := by rfl

theorem sytpShapesSGr_def (p r : ℕ) :
    sytpShapesSGr p r = stratumW0 p r ∪ (Finset.Icc 1 (r - 1)).biUnion (stratumWs p r) := by rfl

theorem mem_sytpShapesGr_iff {p r : ℕ} {μ : YoungDiagram} :
    μ ∈ sytpShapesGr p r ↔
      μ ∈ stratumV0 p r ∨ ∃ s ∈ Finset.Icc 1 r, μ ∈ stratumVs p r s := by
  simp [sytpShapesGr]

theorem mem_sytpShapesSGr_iff {p r : ℕ} {μ : YoungDiagram} :
    μ ∈ sytpShapesSGr p r ↔
      μ ∈ stratumW0 p r ∨ ∃ s ∈ Finset.Icc 1 (r - 1), μ ∈ stratumWs p r s := by
  simp [sytpShapesSGr]

theorem SYTpGr.mem_sytpShapesGr {p r : ℕ} {μ : YoungDiagram} (T : SYTpGr p r μ) :
    μ ∈ sytpShapesGr p r := by
  rw [mem_sytpShapesGr_iff]
  rcases T.validChain with ⟨h0, _⟩ | ⟨s, hs, hvs⟩
  · exact Or.inl h0
  · exact Or.inr ⟨s, hs, hvs.mem_stratumVs⟩

theorem SYTpSGr.mem_sytpShapesSGr {p r : ℕ} {μ : YoungDiagram} (T : SYTpSGr p r μ) :
    μ ∈ sytpShapesSGr p r := by
  rw [mem_sytpShapesSGr_iff]
  rcases T.validChain with ⟨h0, _⟩ | ⟨s, hs, hws⟩
  · exact Or.inl h0
  · exact Or.inr ⟨s, hs, hws.2.2.1⟩

theorem isEmpty_sytpGr_of_not_mem {p r : ℕ} {μ : YoungDiagram}
    (h : μ ∉ sytpShapesGr p r) : IsEmpty (SYTpGr p r μ) := ⟨fun T ↦ h T.mem_sytpShapesGr⟩

theorem isEmpty_sytpSGr_of_not_mem {p r : ℕ} {μ : YoungDiagram}
    (h : μ ∉ sytpShapesSGr p r) : IsEmpty (SYTpSGr p r μ) := ⟨fun T ↦ h T.mem_sytpShapesSGr⟩

/-- Section 3.1 integer-assignment bijection `SYTpGr p r μ ≃ Fin (irrepDimGr p r μ)` for every
shape $\mu \in \mathrm{sytpShapesGr}\;p\;r$. -/
noncomputable def tableauIndexGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (hμ : μ ∈ sytpShapesGr p r) :
    SYTpGr p r μ ≃ Fin (irrepDimGr p r μ) :=
  if h0 : μ ∈ stratumV0 p r then
    Equiv.ofBijective
      (fun _ ↦ ⟨0, by rw [irrepDimGr_of_mem_stratumV0 h0]; exact Nat.zero_lt_one⟩)
      ⟨fun T₁ T₂ _ ↦ by
          rw [eq_sytpGrOfMemStratumV0 hodd hp h0 T₁, eq_sytpGrOfMemStratumV0 hodd hp h0 T₂],
       fun _ ↦ by
          have hdim := irrepDimGr_of_mem_stratumV0 h0
          exact ⟨sytpGrOfMemStratumV0 h0, Fin.ext (by omega)⟩⟩
  else
    have hex : ∃ s ∈ Finset.Icc 1 r, μ ∈ stratumVs p r s := by
      rcases mem_sytpShapesGr_iff.mp hμ with h0' | hs
      · exact False.elim (h0 h0')
      · exact hs
    let s := Classical.choose hex
    have hs_spec := Classical.choose_spec hex
    have hs_mem : 1 ≤ s ∧ s ≤ r := Finset.mem_Icc.mp hs_spec.1
    have hdim : irrepDimGr p r μ = p ^ (s - 1) * (p - 1) :=
      irrepDimGr_of_mem_stratumVs hodd hp hs_mem.1 hs_mem.2 hs_spec.2
    (sytpVsParamEquiv hodd hp hs_mem.1 hs_mem.2 hs_spec.2).symm.trans
      ((paramToFinDimEquiv hodd hp r s hs_mem.1 hs_mem.2).trans (finCongr hdim.symm))

/-- One-based integer $j \in \{1, \dots, \dim \mu\}$ assigned to $T \in \mathrm{SYTpGr}\;p\;r\;\mu$
($T = P_j$ in Section 3.1). -/
noncomputable def tableauNumberGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (T : SYTpGr p r μ) : ℕ :=
  (tableauIndexGr hodd hp r T.mem_sytpShapesGr T).1 + 1

theorem tableauNumberGr_def {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (T : SYTpGr p r μ) :
    tableauNumberGr hodd hp r T = (tableauIndexGr hodd hp r T.mem_sytpShapesGr T).1 + 1 := by rfl

theorem tableauNumberGr_bounds {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (T : SYTpGr p r μ) :
    1 ≤ tableauNumberGr hodd hp r T ∧ tableauNumberGr hodd hp r T ≤ irrepDimGr p r μ := by
  rw [tableauNumberGr_def]
  have hlt := (tableauIndexGr hodd hp r T.mem_sytpShapesGr T).2; omega

theorem tableauNumberGr_injective {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} {T₁ T₂ : SYTpGr p r μ}
    (h : tableauNumberGr hodd hp r T₁ = tableauNumberGr hodd hp r T₂) : T₁ = T₂ := by
  have hmem := T₁.mem_sytpShapesGr
  exact (tableauIndexGr hodd hp r hmem).injective (Fin.ext (Nat.add_right_cancel h))

theorem exists_tableauNumberGr_eq {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (hμ : μ ∈ sytpShapesGr p r) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ irrepDimGr p r μ) :
    ∃ T : SYTpGr p r μ, tableauNumberGr hodd hp r T = j := by
  let T := (tableauIndexGr hodd hp r hμ).symm ⟨j - 1, by omega⟩
  have hmem : T.mem_sytpShapesGr = hμ := Subsingleton.elim _ _
  refine ⟨T, ?_⟩; rw [tableauNumberGr_def, hmem]; simp [T]; omega

theorem tableauNumberGr_sytpVsParamEquiv {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p)
    (hs : 1 ≤ s) (hsr : s ≤ r) {μ : YoungDiagram} (hμ : μ ∈ stratumVs p r s)
    (param : Fin (p - 1) × (Fin (s - 1) → Fin p)) :
    tableauNumberGr hodd hp r (sytpVsParamEquiv hodd hp hs hsr hμ param) =
      (paramToFinDimEquiv hodd hp r s hs hsr param).1 + 1 := by
  have hnot0 : μ ∉ stratumV0 p r :=
    Finset.disjoint_right.mp (disjoint_stratumV0_stratumVs hodd hp hs) hμ
  simp only [tableauNumberGr, tableauIndexGr, hnot0, ↓reduceDIte]
  let hex : ∃ x ∈ Finset.Icc 1 r, μ ∈ stratumVs p r x := by
    rcases mem_sytpShapesGr_iff.mp
        (sytpVsParamEquiv hodd hp hs hsr hμ param).mem_sytpShapesGr with h0' | hs'
    · exact False.elim (hnot0 h0')
    · exact hs'
  have hchoose : Classical.choose hex = s := by
    have hspec := Classical.choose_spec hex
    by_contra hne
    have hdisj := pairwiseDisjoint_stratumVs (r := r) hp
      (Finset.mem_coe.mpr hspec.1) (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hs, hsr⟩)) hne
    exact Finset.disjoint_left.mp hdisj hspec.2 hμ
  change (((sytpVsParamEquiv hodd hp
      (Finset.mem_Icc.mp (Classical.choose_spec hex).1).1
      (Finset.mem_Icc.mp (Classical.choose_spec hex).1).2
      (Classical.choose_spec hex).2).symm.trans
      ((paramToFinDimEquiv hodd hp r (Classical.choose hex)
        (Finset.mem_Icc.mp (Classical.choose_spec hex).1).1
        (Finset.mem_Icc.mp (Classical.choose_spec hex).1).2).trans
        (finCongr _)))
      (sytpVsParamEquiv hodd hp hs hsr hμ param)).1 + 1 = _
  generalize_proofs hs1 hs2 hμ_ch hdim
  revert hs1 hs2 hμ_ch hdim; rw [hchoose]; intro _ _ _ _
  simp [Equiv.trans_apply, finCongr_apply]

/-- Section 3.1 integer-assignment bijection `SYTpSGr p r μ ≃ Fin (irrepDimSGr p r μ)` for every
shape $\mu \in \mathrm{sytpShapesSGr}\;p\;r$. -/
noncomputable def tableauIndexSGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (hμ : μ ∈ sytpShapesSGr p r) :
    SYTpSGr p r μ ≃ Fin (irrepDimSGr p r μ) :=
  if h0 : μ ∈ stratumW0 p r then
    Equiv.ofBijective
      (fun _ ↦ ⟨0, by rw [irrepDimSGr_of_mem_stratumW0 h0]; exact Nat.zero_lt_one⟩)
      ⟨fun T₁ T₂ _ ↦ by
          rw [eq_sytpSGrOfMemStratumW0 hodd hp h0 T₁, eq_sytpSGrOfMemStratumW0 hodd hp h0 T₂],
       fun _ ↦ by
          have hdim := irrepDimSGr_of_mem_stratumW0 h0
          exact ⟨sytpSGrOfMemStratumW0 h0, Fin.ext (by omega)⟩⟩
  else
    have hex : ∃ s ∈ Finset.Icc 1 (r - 1), μ ∈ stratumWs p r s := by
      rcases mem_sytpShapesSGr_iff.mp hμ with h0' | hs
      · exact False.elim (h0 h0')
      · exact hs
    let s := Classical.choose hex
    have hs_spec := Classical.choose_spec hex
    have hs_mem : 1 ≤ s ∧ s ≤ r - 1 := Finset.mem_Icc.mp hs_spec.1
    have hsr : s + 1 ≤ r := by omega
    have hprev_vs := sytpWsPrevShape_mem_stratumVs hp hs_mem.1 hsr μ
    have hprev_mem : sytpWsPrevShape p r s μ ∈ sytpShapesGr p (r - 1) :=
      mem_sytpShapesGr_iff.mpr (Or.inr ⟨s, Finset.mem_Icc.mpr hs_mem, hprev_vs⟩)
    have hdim_eq : irrepDimGr p (r - 1) (sytpWsPrevShape p r s μ) = irrepDimSGr p r μ := by
      rw [irrepDimGr_of_mem_stratumVs hodd hp hs_mem.1 hs_mem.2 hprev_vs,
        irrepDimSGr_of_mem_stratumWs hodd hp hs_mem.1 hsr hs_spec.2]
    (sytpWsReduceEquiv hodd hp hs_mem.1 hsr hs_spec.2).symm.trans
      ((tableauIndexGr hodd hp (r - 1) hprev_mem).trans (finCongr hdim_eq))

/-- One-based integer $j \in \{1, \dots, \dim \mu\}$ assigned to
$T \in \mathrm{SYTpSGr}\;p\;r\;\mu$ ($T = P_j$ in Section 3.1). -/
noncomputable def tableauNumberSGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (T : SYTpSGr p r μ) : ℕ :=
  (tableauIndexSGr hodd hp r T.mem_sytpShapesSGr T).1 + 1

theorem tableauNumberSGr_def {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (T : SYTpSGr p r μ) :
    tableauNumberSGr hodd hp r T = (tableauIndexSGr hodd hp r T.mem_sytpShapesSGr T).1 + 1 := by
  rfl

theorem tableauNumberSGr_bounds {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (T : SYTpSGr p r μ) :
    1 ≤ tableauNumberSGr hodd hp r T ∧ tableauNumberSGr hodd hp r T ≤ irrepDimSGr p r μ := by
  rw [tableauNumberSGr_def]
  have hlt := (tableauIndexSGr hodd hp r T.mem_sytpShapesSGr T).2; omega

theorem tableauNumberSGr_injective {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} {T₁ T₂ : SYTpSGr p r μ}
    (h : tableauNumberSGr hodd hp r T₁ = tableauNumberSGr hodd hp r T₂) : T₁ = T₂ := by
  have hmem := T₁.mem_sytpShapesSGr
  exact (tableauIndexSGr hodd hp r hmem).injective (Fin.ext (Nat.add_right_cancel h))

theorem exists_tableauNumberSGr_eq {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (hμ : μ ∈ sytpShapesSGr p r) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ irrepDimSGr p r μ) :
    ∃ T : SYTpSGr p r μ, tableauNumberSGr hodd hp r T = j := by
  let T := (tableauIndexSGr hodd hp r hμ).symm ⟨j - 1, by omega⟩
  have hmem : T.mem_sytpShapesSGr = hμ := Subsingleton.elim _ _
  refine ⟨T, ?_⟩; rw [tableauNumberSGr_def, hmem]; simp [T]; omega

/-- Finite type structure on `SYTpGr p r μ` for all $\mu$ when $p \ge 3$ is odd. -/
@[instance_reducible]
noncomputable def fintypeSYTpGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ) (μ : YoungDiagram) :
    Fintype (SYTpGr p r μ) :=
  if hμ : μ ∈ sytpShapesGr p r then
    Fintype.ofEquiv (Fin (irrepDimGr p r μ)) (tableauIndexGr hodd hp r hμ).symm
  else @Fintype.ofIsEmpty _ (isEmpty_sytpGr_of_not_mem hμ)

/-- Finite type structure on `SYTpSGr p r μ` for all $\mu$ when $p \ge 3$ is odd. -/
@[instance_reducible]
noncomputable def fintypeSYTpSGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ) (μ : YoungDiagram) :
    Fintype (SYTpSGr p r μ) :=
  if hμ : μ ∈ sytpShapesSGr p r then
    Fintype.ofEquiv (Fin (irrepDimSGr p r μ)) (tableauIndexSGr hodd hp r hμ).symm
  else @Fintype.ofIsEmpty _ (isEmpty_sytpSGr_of_not_mem hμ)

theorem card_sytpGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (hμ : μ ∈ sytpShapesGr p r) :
    Nat.card (SYTpGr p r μ) = irrepDimGr p r μ := by
  rw [Nat.card_congr (tableauIndexGr hodd hp r hμ), Nat.card_fin]

theorem card_sytpSGr {p : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (r : ℕ)
    {μ : YoungDiagram} (hμ : μ ∈ sytpShapesSGr p r) :
    Nat.card (SYTpSGr p r μ) = irrepDimSGr p r μ := by
  rw [Nat.card_congr (tableauIndexSGr hodd hp r hμ), Nat.card_fin]

/-! ### Part 5: Concrete Verification of Example 3.5 (`Paper2rsl.tex`, lines 448–544) -/

private def fin2Pair (t₁ t₂ : Fin 3) : Fin 2 → Fin 3 :=
  fun m ↦ if m.1 = 0 then t₁ else t₂

private theorem odd_three : Odd 3 := ⟨1, by decide⟩

theorem hookDiagram_11_5_mem_stratumVs : hookDiagram 11 5 ∈ stratumVs 3 3 3 := by
  rw [mem_stratumVs_iff]; refine ⟨5, ⟨?_, ?_⟩, ?_⟩
  · rw [legMinVs_def]; decide
  · rw [legMaxVs_def]; decide
  · rw [sizeVs_def]; rfl

/-- Explicit constructor for the $18$ standard $3$-Young tableaux of shape
$\lambda(11, 5) \in V^3_3$ in Example 3.5 from $(t_0, t_1, t_2)$. -/
noncomputable def example35Tableau (t₀ : Fin 2) (t₁ t₂ : Fin 3) :
    SYTpGr 3 3 (hookDiagram 11 5) :=
  sytpVsParamEquiv (s := 3) odd_three (by decide) (by decide) le_rfl
    hookDiagram_11_5_mem_stratumVs (t₀, fin2Pair t₁ t₂)

theorem example35Tableau_number (hodd : Odd 3) (hp : 3 ≤ 3) (t₀ : Fin 2) (t₁ t₂ : Fin 3) :
    tableauNumberGr hodd hp 3 (example35Tableau t₀ t₁ t₂) =
      caseAIndex 3 3 (fun m ↦ blockTypeNumber 3 0 (if m.1 = 0 then t₁ else t₂).1)
        (caseABaseNumber 3 t₀.1) := by
  have hodd_eq : hodd = odd_three := Subsingleton.elim _ _
  subst hodd_eq
  rw [example35Tableau, tableauNumberGr_sytpVsParamEquiv]
  simpa [fin2Pair] using paramToFinDimEquiv_eq_caseAIndex (r := 3) odd_three hp (by decide) t₀
    (fin2Pair t₁ t₂)

private theorem example35Tableau_entry (t₀ : Fin 2) (t₁ t₂ : Fin 3) (c : ℕ × ℕ) :
    (example35Tableau t₀ t₁ t₂).entry c =
      chainCellEntry (buildChainVs 3 3 3 0 t₀ (fin2Pair t₁ t₂)) (hookDiagram 11 5) c := by
  have hr₀ : (hookDiagram 11 5).colLen 0 - 1 - legMinVs 3 3 3 = 0 := by
    rw [colLen_hookDiagram_zero (by decide), legMinVs_def]; decide
  change chainCellEntry
    (buildChainVs 3 3 3 ((hookDiagram 11 5).colLen 0 - 1 - legMinVs 3 3 3) t₀ (fin2Pair t₁ t₂))
    (hookDiagram 11 5) c = _
  rw [hr₀]

/-- Concrete verification of Example 3.5 (`Paper2rsl.tex`, lines 450–543): for $p = 3, r = 3,
\mu = \lambda(11, 5) \in V^3_3$, the tableaux $P_1, P_2, P_3, P_4, P_{10}, P_{18}$ have the
exact printed row-$0$ and column-$0$ fillings and receive the exact integer assignments
$1, 2, 3, 4, 10, 18$. -/
theorem example_3_5_tableau_numbers_and_rows :
    let hodd : Odd 3 := Nat.odd_iff.mpr (by decide)
    let P1 := example35Tableau 0 1 1
    let P2 := example35Tableau 0 2 1
    let P3 := example35Tableau 0 0 1
    let P4 := example35Tableau 0 1 2
    let P10 := example35Tableau 1 1 1
    let P18 := example35Tableau 1 0 0
    tableauNumberGr hodd (by decide) 3 P1 = 1 ∧
    tableauNumberGr hodd (by decide) 3 P2 = 2 ∧
    tableauNumberGr hodd (by decide) 3 P3 = 3 ∧
    tableauNumberGr hodd (by decide) 3 P4 = 4 ∧
    tableauNumberGr hodd (by decide) 3 P10 = 10 ∧
    tableauNumberGr hodd (by decide) 3 P18 = 18 ∧
    List.map P1.entry [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] = [1, 1, 3, 4, 5, 6] ∧
    List.map P1.entry [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] = [1, 2, 3, 4, 5, 6] ∧
    List.map P2.entry [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] = [1, 1, 3, 4, 5, 5] ∧
    List.map P2.entry [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] = [1, 2, 3, 4, 6, 6] ∧
    List.map P3.entry [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] = [1, 1, 3, 4, 6, 6] ∧
    List.map P3.entry [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] = [1, 2, 3, 4, 5, 5] ∧
    List.map P4.entry [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] = [1, 1, 3, 3, 5, 6] ∧
    List.map P4.entry [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] = [1, 2, 4, 4, 5, 6] ∧
    List.map P10.entry [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] = [1, 2, 3, 4, 5, 6] ∧
    List.map P10.entry [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] = [1, 1, 3, 4, 5, 6] ∧
    List.map P18.entry [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)] = [1, 2, 4, 4, 6, 6] ∧
    List.map P18.entry [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] = [1, 1, 3, 3, 5, 5] := by
  simp [example35Tableau_number, example35Tableau_entry, buildChainVs, fin2Pair, sizeVs_def,
    legMinVs_def, addHookBlock_hookDiagram, chainCellEntry, mem_hookDiagram_iff,
    List.findIdx_cons, caseAIndex, blockTypeNumber, caseABaseNumber, Fin.sum_univ_two]

/-- Concrete verification of the Example 3.5 index typo (`Paper2rsl.tex`, line 541): for
$P_{18}$, row $0$ begins with $[1, 2]$ ($t_0 = 1$), giving $i_3 = 2$ and index $18$, whereas
substituting the printed $i_3 = 3$ into Case (a) Step 4 yields $27 \notin \{1, \dots, 18\}$. -/
theorem example_3_5_printed_i3_eq_three_ne :
    let hodd : Odd 3 := Nat.odd_iff.mpr (by decide)
    caseAIndex 3 3 (fun _ ↦ 3) 3 = 27 ∧
    caseAIndex 3 3 (fun _ ↦ 3) (caseABaseNumber 3 1) = 18 ∧
    tableauNumberGr hodd (by decide) 3 (example35Tableau 1 0 0) = 18 ∧
    caseAIndex 3 3 (fun _ ↦ 3) 3 ≠ tableauNumberGr hodd (by decide) 3 (example35Tableau 1 0 0) := by
  have h18 := example_3_5_tableau_numbers_and_rows.2.2.2.2.2.1
  have hca : caseAIndex 3 3 (fun _ ↦ 3) 3 = 27 := by
    simp [caseAIndex, Fin.sum_univ_two]
  have hcb : caseAIndex 3 3 (fun _ ↦ 3) (caseABaseNumber 3 1) = 18 := by
    simp [caseAIndex, caseABaseNumber, Fin.sum_univ_two]
  refine ⟨hca, hcb, h18, ?_⟩
  omega

end Papers.arxiv_2507_00580
