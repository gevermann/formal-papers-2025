module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.MessagePassing
public import Papers.arxiv_2512_09355.EquitableLP

/-!
# ReLU-MLP Realization of Unanchored Bipartite 1-WL Functions

This module constructs ReLU-MLP bipartite MPNNs matching unanchored bipartite 1-WL colorings on
finite MILP datasets (`exists_relu_mpnn_realizing_bipartiteWL`), together with finite-set
ReLU-MLP interpolation and base-`B` multiset encoding helpers shared with
`AnchoredWLRealization`:

1. **Finite-set ReLU-MLP helpers**: `exists_relu_mlp_on_finset`,
   `exists_relu_mlp_two_on_finset`, `exists_relu_mlp_three_on_finset`, and
   `exists_relu_mlp_edge_on_finset` wrap `NeuralNetwork.exists_relu_ann_vec_eqOn`.
2. **Base-`B` multiset encoding**: `powCode`, `powCode_injOn`, and `sum_powCode_injOn` wrap
   `NeuralNetwork.multiset_eq_of_sum_pow_eq`.
3. **Unanchored MPNN realization**: `exists_relu_mpnn_realizing_bipartiteWL`.

## Source correspondence

Supports the finite-dataset proofs of `thm:obj` (`main.tex:357-363`) and `thm:sol`
(`main.tex:365-374`).
-/

public section

namespace Papers.arxiv_2512_09355

open NeuralNetwork

/-! ### Finite-Set ReLU-MLP Realization Helpers -/

/-- Realize any function on a finite set `S` encoded injectively into `ℝ^dIn` by a ReLU MLP. -/
lemma exists_relu_mlp_on_finset {α : Type*} {dIn dOut : ℕ}
    (S : Finset α) (enc : α → (Fin dIn → ℝ)) (hinj : Set.InjOn enc S)
    (f : α → (Fin dOut → ℝ)) :
    ∃ fn : (Fin dIn → ℝ) → (Fin dOut → ℝ),
      IsReluMLP fn ∧ ∀ a ∈ S, fn (enc a) = f a := by
  classical
  let A : Finset (Fin dIn → ℝ) := S.image enc
  let g : (Fin dIn → ℝ) → (Fin dOut → ℝ) := fun z ↦
    if hz : z ∈ A then f (Classical.choose (Finset.mem_image.mp hz)) else 0
  obtain ⟨Φ, hin, hout, _, hΦ⟩ := exists_relu_ann_vec_eqOn A g
  refine ⟨Φ.realizeAt relu hin hout, (isReluMLP_def _).mpr ⟨Φ, hin, hout, fun _ ↦ rfl⟩,
    fun a ha ↦ ?_⟩
  have hmem : enc a ∈ A := Finset.mem_image_of_mem enc ha
  rw [hΦ (enc a) hmem]
  simp only [g, dite_eq_left hmem]
  have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
  exact congrArg f (hinj (Finset.mem_coe.mpr hspec.1) (Finset.mem_coe.mpr ha) hspec.2)

/-- Realize any binary function on a finite set `S` encoded injectively into `ℝ^d₁ × ℝ^d₂` by a
ReLU MLP (`IsReluMLPTwo`). -/
lemma exists_relu_mlp_two_on_finset {α : Type*} {d₁ d₂ dOut : ℕ}
    (S : Finset α) (enc₁ : α → (Fin d₁ → ℝ)) (enc₂ : α → (Fin d₂ → ℝ))
    (hinj : Set.InjOn (fun a ↦ (enc₁ a, enc₂ a)) S)
    (f : α → (Fin dOut → ℝ)) :
    ∃ fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ),
      IsReluMLPTwo fn ∧ ∀ a ∈ S, fn (enc₁ a) (enc₂ a) = f a := by
  let enc : α → Fin (d₁ + d₂) → ℝ := fun a ↦ Fin.append (enc₁ a) (enc₂ a)
  have henc_inj : Set.InjOn enc S := by
    intro a ha b hb hab
    refine hinj ha hb (Prod.ext ?_ ?_)
    · simpa [enc] using congrArg finLeft hab
    · simpa [enc] using congrArg finRight hab
  obtain ⟨fn₁, hmlp₁, hfn⟩ := exists_relu_mlp_on_finset S enc henc_inj f
  rw [isReluMLP_def] at hmlp₁
  obtain ⟨Φ, hin, hout, hΦ⟩ := hmlp₁
  refine ⟨fun x y ↦ Φ.realizeAt relu hin hout (Fin.append x y),
    (isReluMLPTwo_iff _).mpr ⟨Φ, hin, hout, fun _ _ ↦ rfl⟩, fun a ha ↦ ?_⟩
  simpa [← hΦ (enc a), enc] using hfn a ha

/-- Realize any ternary function on a finite set `S` encoded injectively into `ℝ^d₁ × ℝ^d₂ × ℝ^d₃`
by a ReLU MLP (`IsReluMLPThree`). -/
lemma exists_relu_mlp_three_on_finset {α : Type*} {d₁ d₂ d₃ dOut : ℕ}
    (S : Finset α) (enc₁ : α → (Fin d₁ → ℝ)) (enc₂ : α → (Fin d₂ → ℝ))
    (enc₃ : α → (Fin d₃ → ℝ))
    (hinj : Set.InjOn (fun a ↦ (enc₁ a, enc₂ a, enc₃ a)) S)
    (f : α → (Fin dOut → ℝ)) :
    ∃ fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin d₃ → ℝ) → (Fin dOut → ℝ),
      IsReluMLPThree fn ∧ ∀ a ∈ S, fn (enc₁ a) (enc₂ a) (enc₃ a) = f a := by
  let enc : α → Fin (d₁ + (d₂ + d₃)) → ℝ :=
    fun a ↦ Fin.append (enc₁ a) (Fin.append (enc₂ a) (enc₃ a))
  have henc_inj : Set.InjOn enc S := by
    intro a ha b hb hab
    refine hinj ha hb (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simpa [enc] using congrArg finLeft hab
    · simpa [enc] using congrArg (fun z ↦ finLeft (finRight z)) hab
    · simpa [enc] using congrArg (fun z ↦ finRight (finRight z)) hab
  obtain ⟨fn₁, hmlp₁, hfn⟩ := exists_relu_mlp_on_finset S enc henc_inj f
  rw [isReluMLP_def] at hmlp₁
  obtain ⟨Φ, hin, hout, hΦ⟩ := hmlp₁
  refine ⟨fun x y w ↦ Φ.realizeAt relu hin hout (Fin.append x (Fin.append y w)),
    (isReluMLPThree_iff _).mpr ⟨Φ, hin, hout, fun _ _ _ ↦ rfl⟩, fun a ha ↦ ?_⟩
  simpa [← hΦ (enc a), enc] using hfn a ha

/-- Realize an edge-message function taking `(enc₁ a, enc₂ a)` with scalar edge weight `enc₂ a`
by a ReLU MLP (`IsReluMLPTwo`). -/
lemma exists_relu_mlp_edge_on_finset {α : Type*} {d₁ dOut : ℕ}
    (S : Finset α) (enc₁ : α → (Fin d₁ → ℝ)) (enc₂ : α → ℝ)
    (hinj : Set.InjOn (fun a ↦ (enc₁ a, enc₂ a)) S)
    (f : α → (Fin dOut → ℝ)) :
    ∃ fn : (Fin d₁ → ℝ) → ℝ → (Fin dOut → ℝ),
      IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ fn t (e 0)) ∧
      ∀ a ∈ S, fn (enc₁ a) (enc₂ a) = f a := by
  have hinj' : Set.InjOn (fun a ↦ (enc₁ a, (![enc₂ a] : Fin 1 → ℝ))) S := by
    intro a ha b hb hab
    have h1 : enc₁ a = enc₁ b := congrArg Prod.fst hab
    have h2 : enc₂ a = enc₂ b := congrFun (congrArg Prod.snd hab) 0
    exact hinj ha hb (Prod.ext h1 h2)
  obtain ⟨fn₂, hmlp, hfn⟩ := exists_relu_mlp_two_on_finset S enc₁ (fun a ↦ ![enc₂ a]) hinj' f
  refine ⟨fun t r ↦ fn₂ t ![r], ?_, hfn⟩
  have heq : (fun t (e : Fin 1 → ℝ) ↦ fn₂ t ![e 0]) = fn₂ := by
    ext t e k
    have hvec : (![e 0] : Fin 1 → ℝ) = e := by
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rfl
    rw [hvec]
  rw [heq]
  exact hmlp

/-! ### Base-`B` Multiset Encoding Helpers -/

private noncomputable def finsetIdx {α : Type*} (E : Finset α) (a : α) : ℕ := by
  classical
  exact if ha : a ∈ E then (E.equivFin ⟨a, ha⟩).1 else 0

private lemma finsetIdx_injOn {α : Type*} (E : Finset α) : Set.InjOn (finsetIdx E) E := by
  classical
  intro a ha b hb heq
  have ha' : a ∈ E := Finset.mem_coe.mp ha
  have hb' : b ∈ E := Finset.mem_coe.mp hb
  simp only [finsetIdx, dite_eq_left ha', dite_eq_left hb'] at heq
  exact congrArg Subtype.val (E.equivFin.injective (Fin.ext heq))

/-- 1D base-`B` power encoding `![(B : ℝ) ^ idx(a)]` of elements in a finite set `E`. -/
noncomputable def powCode {α : Type*} (E : Finset α) (B : ℕ) (a : α) : Fin 1 → ℝ :=
  ![(B : ℝ) ^ (finsetIdx E a)]

/-- Injectivity of `powCode E B` on `E` when `2 ≤ B`. -/
lemma powCode_injOn {α : Type*} (E : Finset α) {B : ℕ} (hB : 2 ≤ B) :
    Set.InjOn (powCode E B) E := by
  intro a ha b hb heq
  have h0 : ((B : ℝ) ^ (finsetIdx E a)) = ((B : ℝ) ^ (finsetIdx E b)) := by
    simpa [powCode] using congrFun heq 0
  have hnat : B ^ (finsetIdx E a) = B ^ (finsetIdx E b) := by
    exact_mod_cast h0
  exact finsetIdx_injOn E ha hb (Nat.pow_right_injective (by omega) hnat)

private lemma multiset_eq_of_map_injOn {α β : Type*} (E : Finset α) (idx : α → β)
    (hinj : Set.InjOn idx E) {s₁ s₂ : Multiset α}
    (hs₁ : ∀ a ∈ s₁, a ∈ E) (hs₂ : ∀ a ∈ s₂, a ∈ E)
    (heq : s₁.map idx = s₂.map idx) : s₁ = s₂ := by
  classical
  induction s₁ using Multiset.induction_on generalizing s₂ with
  | empty =>
    rw [Multiset.map_zero] at heq
    have h0 : s₂.map idx = 0 := heq.symm
    rw [Multiset.map_eq_zero] at h0
    exact h0.symm
  | cons a s₁ ih =>
    rw [Multiset.map_cons] at heq
    have hmem : idx a ∈ s₂.map idx := by
      rw [← heq]
      exact Multiset.mem_cons_self _ _
    obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp hmem
    obtain ⟨s₂', rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.map_cons, hfb, Multiset.cons_inj_right] at heq
    have haE : a ∈ E := hs₁ a (Multiset.mem_cons_self a s₁)
    have hbE : b ∈ E := hs₂ b (Multiset.mem_cons_self b s₂')
    have hab : a = b := (hinj hbE haE hfb).symm
    subst hab
    congr 1
    exact ih (fun x hx ↦ hs₁ x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ hs₂ x (Multiset.mem_cons_of_mem hx)) heq

private lemma multiset_sum_apply_zero (s : Multiset (Fin 1 → ℝ)) :
    s.sum 0 = (s.map fun v ↦ v 0).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons v t ih => simp [ih]

/-- Injectivity of multiset summation under `powCode E B` across multisets of cardinality `< B`
supported in `E`. -/
lemma sum_powCode_injOn {α : Type*} (E : Finset α) {B : ℕ}
    (M : Finset (Multiset α)) (hM : ∀ s ∈ M, (∀ a ∈ s, a ∈ E) ∧ s.card < B) :
    Set.InjOn (fun s : Multiset α ↦ (s.map (powCode E B)).sum) M := by
  intro s₁ hs₁ s₂ hs₂ heq
  obtain ⟨hs₁E, hs₁c⟩ := hM s₁ (Finset.mem_coe.mp hs₁)
  obtain ⟨hs₂E, hs₂c⟩ := hM s₂ (Finset.mem_coe.mp hs₂)
  have h0 : (s₁.map (powCode E B)).sum 0 = (s₂.map (powCode E B)).sum 0 := congrFun heq 0
  rw [multiset_sum_apply_zero, multiset_sum_apply_zero, Multiset.map_map, Multiset.map_map] at h0
  have h0' :
      ((s₁.map (finsetIdx E)).map fun k ↦ (B : ℝ) ^ k).sum =
        ((s₂.map (finsetIdx E)).map fun k ↦ (B : ℝ) ^ k).sum := by
    simpa only [Multiset.map_map, Function.comp_def, powCode, Matrix.cons_val_zero] using h0
  have hc₁ : ∀ k, (s₁.map (finsetIdx E)).count k < B := fun k ↦ by
    calc (s₁.map (finsetIdx E)).count k ≤ (s₁.map (finsetIdx E)).card := Multiset.count_le_card _ _
      _ = s₁.card := Multiset.card_map _ _
      _ < B := hs₁c
  have hc₂ : ∀ k, (s₂.map (finsetIdx E)).count k < B := fun k ↦ by
    calc (s₂.map (finsetIdx E)).count k ≤ (s₂.map (finsetIdx E)).card := Multiset.count_le_card _ _
      _ = s₂.card := Multiset.card_map _ _
      _ < B := hs₂c
  exact multiset_eq_of_map_injOn E (finsetIdx E) (finsetIdx_injOn E) hs₁E hs₂E
    (multiset_eq_of_sum_pow_eq hc₁ hc₂ h0')

/-! ### ReLU-MPNN Realization of Unanchored Bipartite 1-WL Functions -/

/-- Any target map on a finite dataset `D` of MILPs that depends only on the stabilized
unanchored bipartite 1-WL summary `(bipartiteConsMultiset, bipartiteVarMultiset,
bipartiteVarColor)` at round `L` is realized identically by a 1D-hidden-dimension ReLU
`BipartiteMPNN`. -/
theorem exists_relu_mpnn_realizing_bipartiteWL
    (D : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2)) (L dOut : ℕ)
    (target : {m n : ℕ} → StandardMILP m n → Fin n → (Fin dOut → ℝ))
    (htarg : ∀ x₁ ∈ D, ∀ x₂ ∈ D, ∀ j₁ : Fin x₁.1.2, ∀ j₂ : Fin x₂.1.2,
      bipartiteConsMultiset x₁.2 L = bipartiteConsMultiset x₂.2 L →
      bipartiteVarMultiset x₁.2 L = bipartiteVarMultiset x₂.2 L →
      bipartiteVarColor x₁.2 L j₁ = bipartiteVarColor x₂.2 L j₂ →
      target x₁.2 j₁ = target x₂.2 j₂) :
    ∃ net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) dOut,
      net.IsMLP ∧ ∀ x ∈ D, ∀ j : Fin x.1.2, net.eval x.2 j = target x.2 j := by
  classical
  let B : ℕ := 2 + D.sup fun x ↦ max x.1.1 x.1.2
  have hB : 2 ≤ B := by omega
  have hmB : ∀ x ∈ D, x.1.1 < B := fun x hx ↦ by
    have hle : max x.1.1 x.1.2 ≤ D.sup fun y ↦ max y.1.1 y.1.2 :=
      Finset.le_sup (f := fun y ↦ max y.1.1 y.1.2) hx
    have h1 := le_max_left x.1.1 x.1.2
    omega
  have hnB : ∀ x ∈ D, x.1.2 < B := fun x hx ↦ by
    have hle : max x.1.1 x.1.2 ≤ D.sup fun y ↦ max y.1.1 y.1.2 :=
      Finset.le_sup (f := fun y ↦ max y.1.1 y.1.2) hx
    have h2 := le_max_right x.1.1 x.1.2
    omega
  let consSet : (l : ℕ) → Finset (BipartiteColor l) := fun l ↦
    D.biUnion fun x ↦ Finset.univ.image (bipartiteConsColor x.2 l)
  let varSet : (l : ℕ) → Finset (BipartiteColor l) := fun l ↦
    D.biUnion fun x ↦ Finset.univ.image (bipartiteVarColor x.2 l)
  let vcSet : (l : ℕ) → Finset (BipartiteColor l × ℝ) := fun l ↦
    D.biUnion fun x ↦ Finset.univ.biUnion fun i : Fin x.1.1 ↦
      (x.2.varNeighbors i).image fun j ↦ (bipartiteVarColor x.2 l j, x.2.A i j)
  let cvSet : (l : ℕ) → Finset (BipartiteColor l × ℝ) := fun l ↦
    D.biUnion fun x ↦ Finset.univ.biUnion fun j : Fin x.1.2 ↦
      (x.2.consNeighbors j).image fun i ↦ (bipartiteConsColor x.2 l i, x.2.A i j)
  have hcons_mem : ∀ l {x} (hx : x ∈ D) (i : Fin x.1.1),
      bipartiteConsColor x.2 l i ∈ consSet l := fun l x hx i ↦
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hvar_mem : ∀ l {x} (hx : x ∈ D) (j : Fin x.1.2),
      bipartiteVarColor x.2 l j ∈ varSet l := fun l x hx j ↦
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  have hvc_mem : ∀ l {x} (hx : x ∈ D) (i : Fin x.1.1) {j : Fin x.1.2},
      j ∈ x.2.varNeighbors i → (bipartiteVarColor x.2 l j, x.2.A i j) ∈ vcSet l :=
    fun l x hx i j hj ↦
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hj⟩⟩
  have hcv_mem : ∀ l {x} (hx : x ∈ D) (j : Fin x.1.2) {i : Fin x.1.1},
      i ∈ x.2.consNeighbors j → (bipartiteConsColor x.2 l i, x.2.A i j) ∈ cvSet l :=
    fun l x hx j i hi ↦
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hi⟩⟩
  have cons_mem_rep : ∀ {l c}, c ∈ consSet l →
      ∃ x ∈ D, ∃ i : Fin x.1.1, bipartiteConsColor x.2 l i = c := by
    intro l c hc
    obtain ⟨x, hx, h1⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    exact ⟨x, hx, i, hi⟩
  have var_mem_rep : ∀ {l c}, c ∈ varSet l →
      ∃ x ∈ D, ∃ j : Fin x.1.2, bipartiteVarColor x.2 l j = c := by
    intro l c hc
    obtain ⟨x, hx, h1⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h1
    exact ⟨x, hx, j, hj⟩
  let extractCons0 : BipartiteColor 0 → Fin 1 → ℝ
    | .inl v => v
    | .inr _ => 0
  have hinj_cons0 : Set.InjOn extractCons0 (consSet 0) := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨x₁, _, i₁, rfl⟩ := cons_mem_rep (Finset.mem_coe.mp hc₁)
    obtain ⟨x₂, _, i₂, rfl⟩ := cons_mem_rep (Finset.mem_coe.mp hc₂)
    rw [bipartiteConsColor_zero, bipartiteConsColor_zero] at heq ⊢
    exact congrArg Sum.inl heq
  obtain ⟨p0, hp0_mlp, hp0_eq⟩ := exists_relu_mlp_on_finset (consSet 0) extractCons0
    hinj_cons0 (powCode (consSet 0) B)
  let extractVar0 : BipartiteColor 0 → Fin 6 → ℝ
    | .inr v => v
    | .inl _ => 0
  have hinj_var0 : Set.InjOn extractVar0 (varSet 0) := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨x₁, _, j₁, rfl⟩ := var_mem_rep (Finset.mem_coe.mp hc₁)
    obtain ⟨x₂, _, j₂, rfl⟩ := var_mem_rep (Finset.mem_coe.mp hc₂)
    rw [bipartiteVarColor_zero, bipartiteVarColor_zero] at heq ⊢
    exact congrArg Sum.inr heq
  obtain ⟨q0, hq0_mlp, hq0_eq⟩ := exists_relu_mlp_on_finset (varSet 0) extractVar0
    hinj_var0 (powCode (varSet 0) B)
  have hf_step : ∀ l : ℕ, ∃ fn : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ),
      IsReluMLPTwo (fun t (e : Fin 1 → ℝ) ↦ fn t (e 0)) ∧
      ∀ e ∈ vcSet l, fn (powCode (varSet l) B e.1) e.2 = powCode (vcSet l) B e := by
    intro l
    refine exists_relu_mlp_edge_on_finset (vcSet l)
      (fun e ↦ powCode (varSet l) B e.1) (fun e ↦ e.2) ?_ (powCode (vcSet l) B)
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨x₁, hx₁, h1⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₁)
    obtain ⟨i₁, _, h2⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp h2
    subst hj₁
    obtain ⟨x₂, hx₂, h1'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₂)
    obtain ⟨i₂, _, h2'⟩ := Finset.mem_biUnion.mp h1'
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp h2'
    subst hj₂
    have hfst : powCode (varSet l) B (bipartiteVarColor x₁.2 l j₁) =
        powCode (varSet l) B (bipartiteVarColor x₂.2 l j₂) := congrArg Prod.fst heq
    have hsnd : x₁.2.A i₁ j₁ = x₂.2.A i₂ j₂ := congrArg Prod.snd heq
    have hc := powCode_injOn (varSet l) hB (hvar_mem l hx₁ j₁) (hvar_mem l hx₂ j₂) hfst
    exact Prod.ext hc hsnd
  have hg_step : ∀ l : ℕ, ∃ fn : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ),
      IsReluMLPTwo (fun s (e : Fin 1 → ℝ) ↦ fn s (e 0)) ∧
      ∀ e ∈ cvSet l, fn (powCode (consSet l) B e.1) e.2 = powCode (cvSet l) B e := by
    intro l
    refine exists_relu_mlp_edge_on_finset (cvSet l)
      (fun e ↦ powCode (consSet l) B e.1) (fun e ↦ e.2) ?_ (powCode (cvSet l) B)
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨x₁, hx₁, h1⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₁)
    obtain ⟨j₁, _, h2⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp h2
    subst hi₁
    obtain ⟨x₂, hx₂, h1'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he₂)
    obtain ⟨j₂, _, h2'⟩ := Finset.mem_biUnion.mp h1'
    obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp h2'
    subst hi₂
    have hfst : powCode (consSet l) B (bipartiteConsColor x₁.2 l i₁) =
        powCode (consSet l) B (bipartiteConsColor x₂.2 l i₂) := congrArg Prod.fst heq
    have hsnd : x₁.2.A i₁ j₁ = x₂.2.A i₂ j₂ := congrArg Prod.snd heq
    have hc := powCode_injOn (consSet l) hB (hcons_mem l hx₁ i₁) (hcons_mem l hx₂ i₂) hfst
    exact Prod.ext hc hsnd
  have hp_step : ∀ l : ℕ, ∃ fn : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ),
      IsReluMLPTwo fn ∧
      ∀ c ∈ consSet (l + 1),
        fn (powCode (consSet l) B c.1) (c.2.map (powCode (vcSet l) B)).sum =
          powCode (consSet (l + 1)) B c := by
    intro l
    let nbrMs : Finset (Multiset (BipartiteColor l × ℝ)) :=
      (consSet (l + 1)).image fun c : BipartiteColor (l + 1) ↦ c.2
    have hms_prop : ∀ s ∈ nbrMs, (∀ e ∈ s, e ∈ vcSet l) ∧ s.card < B := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨x, hx, i, rfl⟩ := cons_mem_rep hc
      rw [bipartiteConsColor_succ]
      constructor
      · intro e he
        obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp he
        exact hvc_mem l hx i (Finset.mem_coe.mp hj)
      · rw [Multiset.card_map, ← Finset.card_def]
        exact lt_of_le_of_lt (Finset.card_le_univ _) (by simpa using hnB x hx)
    refine exists_relu_mlp_two_on_finset (consSet (l + 1))
      (fun c ↦ powCode (consSet l) B c.1)
      (fun c ↦ (c.2.map (powCode (vcSet l) B)).sum) ?_ (powCode (consSet (l + 1)) B)
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨x₁, hx₁, i₁, hceq₁⟩ := cons_mem_rep (Finset.mem_coe.mp hc₁)
    obtain ⟨x₂, hx₂, i₂, hceq₂⟩ := cons_mem_rep (Finset.mem_coe.mp hc₂)
    have h1 : powCode (consSet l) B c₁.1 = powCode (consSet l) B c₂.1 := congrArg Prod.fst heq
    have h1' := powCode_injOn (consSet l) hB
      (by rw [← hceq₁, bipartiteConsColor_succ]; exact hcons_mem l hx₁ i₁)
      (by rw [← hceq₂, bipartiteConsColor_succ]; exact hcons_mem l hx₂ i₂) h1
    have h2 : (c₁.2.map (powCode (vcSet l) B)).sum = (c₂.2.map (powCode (vcSet l) B)).sum :=
      congrArg Prod.snd heq
    have h2' := sum_powCode_injOn (vcSet l) nbrMs hms_prop
      (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc₁))
      (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc₂)) h2
    exact Prod.ext h1' h2'
  have hq_step : ∀ l : ℕ, ∃ fn : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ),
      IsReluMLPTwo fn ∧
      ∀ c ∈ varSet (l + 1),
        fn (powCode (varSet l) B c.1) (c.2.map (powCode (cvSet l) B)).sum =
          powCode (varSet (l + 1)) B c := by
    intro l
    let nbrMs : Finset (Multiset (BipartiteColor l × ℝ)) :=
      (varSet (l + 1)).image fun c : BipartiteColor (l + 1) ↦ c.2
    have hms_prop : ∀ s ∈ nbrMs, (∀ e ∈ s, e ∈ cvSet l) ∧ s.card < B := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨x, hx, j, rfl⟩ := var_mem_rep hc
      rw [bipartiteVarColor_succ]
      constructor
      · intro e he
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp he
        exact hcv_mem l hx j (Finset.mem_coe.mp hi)
      · rw [Multiset.card_map, ← Finset.card_def]
        exact lt_of_le_of_lt (Finset.card_le_univ _) (by simpa using hmB x hx)
    refine exists_relu_mlp_two_on_finset (varSet (l + 1))
      (fun c ↦ powCode (varSet l) B c.1)
      (fun c ↦ (c.2.map (powCode (cvSet l) B)).sum) ?_ (powCode (varSet (l + 1)) B)
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨x₁, hx₁, j₁, hceq₁⟩ := var_mem_rep (Finset.mem_coe.mp hc₁)
    obtain ⟨x₂, hx₂, j₂, hceq₂⟩ := var_mem_rep (Finset.mem_coe.mp hc₂)
    have h1 : powCode (varSet l) B c₁.1 = powCode (varSet l) B c₂.1 := congrArg Prod.fst heq
    have h1' := powCode_injOn (varSet l) hB
      (by rw [← hceq₁, bipartiteVarColor_succ]; exact hvar_mem l hx₁ j₁)
      (by rw [← hceq₂, bipartiteVarColor_succ]; exact hvar_mem l hx₂ j₂) h1
    have h2 : (c₁.2.map (powCode (cvSet l) B)).sum = (c₂.2.map (powCode (cvSet l) B)).sum :=
      congrArg Prod.snd heq
    have h2' := sum_powCode_injOn (cvSet l) nbrMs hms_prop
      (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc₁))
      (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc₂)) h2
    exact Prod.ext h1' h2'
  let Key := Multiset (BipartiteColor L) × Multiset (BipartiteColor L) × BipartiteColor L
  let keySet : Finset Key :=
    D.biUnion fun x ↦ Finset.univ.image fun j : Fin x.1.2 ↦
      (bipartiteConsMultiset x.2 L, bipartiteVarMultiset x.2 L, bipartiteVarColor x.2 L j)
  let keyConsMs : Finset (Multiset (BipartiteColor L)) :=
    D.image fun x ↦ bipartiteConsMultiset x.2 L
  let keyVarMs : Finset (Multiset (BipartiteColor L)) :=
    D.image fun x ↦ bipartiteVarMultiset x.2 L
  have hkeyCons_prop : ∀ s ∈ keyConsMs, (∀ c ∈ s, c ∈ consSet L) ∧ s.card < B := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    constructor
    · intro c hc
      rw [bipartiteConsMultiset_def] at hc
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hc
      exact hcons_mem L hx i
    · rw [bipartiteConsMultiset_def, Multiset.card_map, ← Finset.card_def, Finset.card_fin]
      exact hmB x hx
  have hkeyVar_prop : ∀ s ∈ keyVarMs, (∀ c ∈ s, c ∈ varSet L) ∧ s.card < B := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    constructor
    · intro c hc
      rw [bipartiteVarMultiset_def] at hc
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hc
      exact hvar_mem L hx j
    · rw [bipartiteVarMultiset_def, Multiset.card_map, ← Finset.card_def, Finset.card_fin]
      exact hnB x hx
  let fRead : Key → Fin dOut → ℝ := fun k ↦
    if hk : k ∈ keySet then
      let x := Classical.choose (Finset.mem_biUnion.mp hk)
      let hx := Classical.choose_spec (Finset.mem_biUnion.mp hk)
      let j := Classical.choose (Finset.mem_image.mp hx.2)
      target x.2 j
    else 0
  have hfRead_eq : ∀ {x} (hx : x ∈ D) (j : Fin x.1.2),
      fRead (bipartiteConsMultiset x.2 L, bipartiteVarMultiset x.2 L,
        bipartiteVarColor x.2 L j) = target x.2 j := by
    intro x hx j
    have hmem : (bipartiteConsMultiset x.2 L, bipartiteVarMultiset x.2 L,
        bipartiteVarColor x.2 L j) ∈ keySet :=
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    simp only [fRead, dite_eq_left hmem]
    let hxspec := Classical.choose_spec (Finset.mem_biUnion.mp hmem)
    let hjspec := Classical.choose_spec (Finset.mem_image.mp hxspec.2)
    have hkey : (bipartiteConsMultiset (Classical.choose (Finset.mem_biUnion.mp hmem)).2 L,
          bipartiteVarMultiset (Classical.choose (Finset.mem_biUnion.mp hmem)).2 L,
          bipartiteVarColor (Classical.choose (Finset.mem_biUnion.mp hmem)).2 L
            (Classical.choose (Finset.mem_image.mp hxspec.2))) =
        (bipartiteConsMultiset x.2 L, bipartiteVarMultiset x.2 L, bipartiteVarColor x.2 L j) :=
      hjspec.2
    exact htarg _ hxspec.1 x hx _ j
      (congrArg Prod.fst hkey)
      (congrArg (fun p ↦ p.2.1) hkey)
      (congrArg (fun p ↦ p.2.2) hkey)
  have hinj_read :
      Set.InjOn (fun k : Key ↦
        ((k.1.map (powCode (consSet L) B)).sum,
         (k.2.1.map (powCode (varSet L) B)).sum,
         powCode (varSet L) B k.2.2)) keySet := by
    intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨x₁, hx₁, hk₁'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hk₁)
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hk₁'
    obtain ⟨x₂, hx₂, hk₂'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hk₂)
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hk₂'
    have h1 := sum_powCode_injOn (consSet L) keyConsMs hkeyCons_prop
      (Finset.mem_image_of_mem _ hx₁) (Finset.mem_image_of_mem _ hx₂) (congrArg Prod.fst heq)
    have h2 := sum_powCode_injOn (varSet L) keyVarMs hkeyVar_prop
      (Finset.mem_image_of_mem _ hx₁) (Finset.mem_image_of_mem _ hx₂)
      (congrArg (fun p ↦ p.2.1) heq)
    have h3 := powCode_injOn (varSet L) hB (hvar_mem L hx₁ j₁) (hvar_mem L hx₂ j₂)
      (congrArg (fun p ↦ p.2.2) heq)
    exact Prod.ext h1 (Prod.ext h2 h3)
  obtain ⟨rRead, hr_mlp, hr_eq⟩ := exists_relu_mlp_three_on_finset keySet
    (fun k ↦ (k.1.map (powCode (consSet L) B)).sum)
    (fun k ↦ (k.2.1.map (powCode (varSet L) B)).sum)
    (fun k ↦ powCode (varSet L) B k.2.2) hinj_read fRead
  choose fFn hf_mlp hf_eq using hf_step
  choose gFn hg_mlp hg_eq using hg_step
  choose pFn hp_mlp hp_eq using hp_step
  choose qFn hq_mlp hq_eq using hq_step
  let net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) dOut :=
    { p0 := p0
      q0 := q0
      p := pFn
      q := qFn
      f := fFn
      g := gFn
      r := rRead }
  have hstates : ∀ (l : ℕ) {x} (_hx : x ∈ D),
      (net.layerStates x.2 l).1 = (fun i ↦ powCode (consSet l) B (bipartiteConsColor x.2 l i)) ∧
      (net.layerStates x.2 l).2 = (fun j ↦ powCode (varSet l) B (bipartiteVarColor x.2 l j)) := by
    intro l
    induction l with
    | zero =>
      intro x hx
      constructor
      · ext i k
        have h0 := hp0_eq (bipartiteConsColor x.2 0 i) (hcons_mem 0 hx i)
        simpa [net, extractCons0] using congrFun h0 k
      · ext j k
        have h0 := hq0_eq (bipartiteVarColor x.2 0 j) (hvar_mem 0 hx j)
        simpa [net, extractVar0] using congrFun h0 k
    | succ l ih =>
      intro x hx
      obtain ⟨ihV, ihW⟩ := ih hx
      constructor
      · ext i k
        have hagg :
            ∑ j ∈ x.2.varNeighbors i,
                fFn l (net.layerStates x.2 l |>.2 j) (x.2.A i j) =
              ((bipartiteConsColor x.2 (l + 1) i).2.map (powCode (vcSet l) B)).sum := by
          rw [ihW, Finset.sum_eq_multiset_sum, bipartiteConsColor_succ, Multiset.map_map]
          congr 1
          refine Multiset.map_congr rfl fun j hj ↦ ?_
          exact hf_eq l _ (hvc_mem l hx i (Finset.mem_coe.mp hj))
        have hp := hp_eq l (bipartiteConsColor x.2 (l + 1) i) (hcons_mem (l + 1) hx i)
        simp only [bipartiteConsColor_succ] at hp
        simpa [net, BipartiteMPNN.layerStates_succ, ihV, hagg, bipartiteConsColor_succ] using
          congrFun hp k
      · ext j k
        have hagg :
            ∑ i ∈ x.2.consNeighbors j,
                gFn l (net.layerStates x.2 l |>.1 i) (x.2.A i j) =
              ((bipartiteVarColor x.2 (l + 1) j).2.map (powCode (cvSet l) B)).sum := by
          rw [ihV, Finset.sum_eq_multiset_sum, bipartiteVarColor_succ, Multiset.map_map]
          congr 1
          refine Multiset.map_congr rfl fun i hi ↦ ?_
          exact hg_eq l _ (hcv_mem l hx j (Finset.mem_coe.mp hi))
        have hq := hq_eq l (bipartiteVarColor x.2 (l + 1) j) (hvar_mem (l + 1) hx j)
        simp only [bipartiteVarColor_succ] at hq
        simpa [net, BipartiteMPNN.layerStates_succ, ihW, hagg, bipartiteVarColor_succ] using
          congrFun hq k
  refine ⟨net, ?_, fun x hx j ↦ ?_⟩
  · rw [BipartiteMPNN.isMLP_def]
    exact ⟨hp0_mlp, hq0_mlp, fun l _ ↦ hp_mlp l, fun l _ ↦ hq_mlp l,
      fun l _ ↦ hf_mlp l, fun l _ ↦ hg_mlp l, hr_mlp⟩
  · obtain ⟨hV, hW⟩ := hstates L hx
    have hsumV : ∑ i : Fin x.1.1, (net.layerStates x.2 L).1 i =
        ((bipartiteConsMultiset x.2 L).map (powCode (consSet L) B)).sum := by
      rw [hV, bipartiteConsMultiset_def, Finset.sum_eq_multiset_sum, Multiset.map_map]
      rfl
    have hsumW : ∑ j' : Fin x.1.2, (net.layerStates x.2 L).2 j' =
        ((bipartiteVarMultiset x.2 L).map (powCode (varSet L) B)).sum := by
      rw [hW, bipartiteVarMultiset_def, Finset.sum_eq_multiset_sum, Multiset.map_map]
      rfl
    have htj : (net.layerStates x.2 L).2 j = powCode (varSet L) B (bipartiteVarColor x.2 L j) := by
      rw [hW]
    have hrk := hr_eq (bipartiteConsMultiset x.2 L, bipartiteVarMultiset x.2 L,
        bipartiteVarColor x.2 L j)
      (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    rw [hfRead_eq hx j] at hrk
    rw [BipartiteMPNN.eval_def]
    dsimp only
    rw [hsumV, hsumW, htj]
    exact hrk

end Papers.arxiv_2512_09355
