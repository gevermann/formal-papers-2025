/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Bilotta, "Growing a Modular
   Framework for Modal Systems- HOLMS: a HOL Light Library", arXiv:2506.10048 (v1),
   https://arxiv.org/abs/2506.10048v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10048.Correspondence

/-!
# HOLMS Soundness, Consistency, and the Modal Cube

This module formalizes Sections 1.4, 1.6.1, 4.3.3, and Listings 4.14–4.15 (Theorems 1.6.1–1.6.3,
Figures 1.1–1.2, `modal-Cube.PNG`, and Remark 6) from Antonella Bilotta,
*"Growing a Modular Framework for Modal Systems- HOLMS: a HOL Light Library"*
(`arXiv:2506.10048v1`):

* **Theorems 1.6.1–1.6.2 (Soundness)**: Parametric soundness `GEN_CHAR_VALID` and
  `GEN_APPR_VALID`, all 16 HOLMS instantiated soundness theorems `*_CHAR_VALID` and `*_APPR_VALID`,
  plus soundness for all 17 extended Modal Cube systems (`K5` through `D4B5`).
* **Theorem 1.6.3 (Consistency)**: Nonemptiness of all frame classes (`ITF` through `FRAME` and
  extended cube classes), `GEN_CHAR_CONSISTENT`, `GEN_APPR_CONSISTENT`, and consistency of all 25
  systems (`K, D, T, K4, S4, B, S5, GL` and the extended Modal Cube).
* **Section 1.4 & Figures 1.1–1.2 (Modal Cube Inclusions & Collapse)**: `Extends` monotonicity,
  `GL_schema_4` / `K4_sub_GL` (Lemma 1.4.1), `D_in_T` / `D_sub_T` (Lemma 1.4.2), `B_in_S5` /
  `B_sub_S5` (Lemma 1.4.3), `K4_in_S5` / `S4_sub_S5`, and all syntactic Modal Cube collapses
  (`M = T`, `MB = B`, `M4 = S4`, `KB5 = K4B5 = K4B`, `M5 = M45 = MB5 = M4B = M4B5 = D4B = D4B5 =
  DB5 = S5`).
* **Section 1.6.1 Remark 6 (Separations & Proper Extensions)**: Counterframe non-provability
  theorems (`not_proves_*`), all `ProperlyExtends` edges of the Modal Cube and Chapter 1,
  non-inclusions (`not_extends_*`), and the counterexample `not_extends_S5_B` refuting the reversed
  display $\mathbb{S}\mathbf{5} \subseteq \mathbb{B}$ in Lemma 1.4.3.
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

universe u

/-! ## Section 1.6.1 & Listing 4.14: Theorems 1.6.1–1.6.2 (Soundness) -/

/-- Parametric soundness wrt `CHAR S` directly (`CHAR_VALID`, Theorem 1.6.1). -/
theorem CHAR_VALID {α : Type u} {S : Form → Prop} {H : Set Form} {p : Form}
    (hprov : ModProves S H p)
    (hH : ∀ q ∈ H, valid (CHAR S : Set (Set α × (α → α → Prop))) q) :
    valid (CHAR S : Set (Set α × (α → α → Prop))) p := by
  intro f hf
  have hf_mem := (mem_CHAR_iff S f).mp hf
  exact hprov.holdsIn_of_hyps hf_mem.2 (fun q hq => hH q hq f hf)

/-- Parametric soundness wrt `APPR S` directly (`APPR_VALID`, Theorem 1.6.1). -/
theorem APPR_VALID {α : Type u} {S : Form → Prop} {H : Set Form} {p : Form}
    (hprov : ModProves S H p)
    (hH : ∀ q ∈ H, valid (APPR S : Set (Set α × (α → α → Prop))) q) :
    valid (APPR S : Set (Set α × (α → α → Prop))) p := by
  intro f hf
  have hf_mem := (mem_APPR_iff_axioms S f).mp hf
  exact hprov.holdsIn_of_hyps hf_mem.2 (fun q hq => hH q hq f hf)

/-- **Theorem 1.6.1 (`GEN_CHAR_VALID`, Parametric Soundness w.r.t. Characteristic Frames,
Listing 4.14)**:
If `L = CHAR S`, `[S . H |~ p]`, and every hypothesis in `H` is valid in `L`, then `p` is valid
in `L`. -/
theorem GEN_CHAR_VALID {α : Type u} {S : Form → Prop}
    {L : Set (Set α × (α → α → Prop))} {H : Set Form} {p : Form}
    (hchar : L = CHAR S) (hprov : ModProves S H p) (hH : ∀ q ∈ H, valid L q) :
    valid L p := by
  subst hchar
  exact CHAR_VALID hprov hH

/-- **Theorem 1.6.1 (`GEN_APPR_VALID`, Parametric Soundness w.r.t. Appropriate Finite Frames,
Listing 4.14)**:
If `L = APPR S`, `[S . H |~ p]`, and every hypothesis in `H` is valid in `L`, then `p` is valid
in `L`. -/
theorem GEN_APPR_VALID {α : Type u} {S : Form → Prop}
    {L : Set (Set α × (α → α → Prop))} {H : Set Form} {p : Form}
    (happr : L = APPR S) (hprov : ModProves S H p) (hH : ∀ q ∈ H, valid L q) :
    valid L p := by
  subst happr
  exact APPR_VALID hprov hH

/-- Soundness of `K` w.r.t. `FRAME` (Theorem 1.6.2(1), Listing 4.14 `K_FRAME_VALID`). -/
theorem K_CHAR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves KAx H p)
    (hH : ∀ q ∈ H, valid (FRAME : Set (Set α × (α → α → Prop))) q) :
    valid (FRAME : Set (Set α × (α → α → Prop))) p :=
  GEN_CHAR_VALID FRAME_CHAR_K hprov hH

/-- Soundness of `K` w.r.t. `FiniteFrame` (Theorem 1.6.2(1)). -/
theorem K_APPR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves KAx H p)
    (hH : ∀ q ∈ H, valid (FiniteFrame : Set (Set α × (α → α → Prop))) q) :
    valid (FiniteFrame : Set (Set α × (α → α → Prop))) p :=
  GEN_APPR_VALID FINITE_FRAME_APPR_K hprov hH

/-- Soundness of `D` w.r.t. `SER` (Theorem 1.6.2(2)). -/
theorem D_CHAR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves DAx H p)
    (hH : ∀ q ∈ H, valid (SER : Set (Set α × (α → α → Prop))) q) :
    valid (SER : Set (Set α × (α → α → Prop))) p :=
  GEN_CHAR_VALID SER_CHAR_D hprov hH

/-- Soundness of `D` w.r.t. `SERF` (Theorem 1.6.2(2)). -/
theorem D_APPR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves DAx H p)
    (hH : ∀ q ∈ H, valid (SERF : Set (Set α × (α → α → Prop))) q) :
    valid (SERF : Set (Set α × (α → α → Prop))) p :=
  GEN_APPR_VALID SERF_APPR_D hprov hH

/-- Soundness of `T` w.r.t. `REFL` (Theorem 1.6.2(3), Listing 4.14 `T_REFL_VALID`). -/
theorem T_CHAR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves TAx H p)
    (hH : ∀ q ∈ H, valid (REFL : Set (Set α × (α → α → Prop))) q) :
    valid (REFL : Set (Set α × (α → α → Prop))) p :=
  GEN_CHAR_VALID REFL_CHAR_T hprov hH

/-- Soundness of `T` w.r.t. `RF` (Theorem 1.6.2(3)). -/
theorem T_APPR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves TAx H p)
    (hH : ∀ q ∈ H, valid (RF : Set (Set α × (α → α → Prop))) q) :
    valid (RF : Set (Set α × (α → α → Prop))) p :=
  GEN_APPR_VALID RF_APPR_T hprov hH

/-- Soundness of `K4` w.r.t. `TRANS` (Theorem 1.6.2(4), Listing 4.14 `K4_TRANS_VALID`). -/
theorem K4_CHAR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves K4Ax H p)
    (hH : ∀ q ∈ H, valid (TRANS : Set (Set α × (α → α → Prop))) q) :
    valid (TRANS : Set (Set α × (α → α → Prop))) p :=
  GEN_CHAR_VALID TRANS_CHAR_K4 hprov hH

/-- Soundness of `K4` w.r.t. `TF` (Theorem 1.6.2(4)). -/
theorem K4_APPR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves K4Ax H p)
    (hH : ∀ q ∈ H, valid (TF : Set (Set α × (α → α → Prop))) q) :
    valid (TF : Set (Set α × (α → α → Prop))) p :=
  GEN_APPR_VALID TF_APPR_K4 hprov hH

/-- Soundness of `S4` w.r.t. `S4Frame` (Theorem 1.6.2(5)). -/
theorem S4_CHAR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves S4Ax H p)
    (hH : ∀ q ∈ H, valid (S4Frame : Set (Set α × (α → α → Prop))) q) :
    valid (S4Frame : Set (Set α × (α → α → Prop))) p :=
  GEN_CHAR_VALID S4Frame_CHAR_S4 hprov hH

/-- Soundness of `S4` w.r.t. `S4F` (Theorem 1.6.2(5)). -/
theorem S4_APPR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves S4Ax H p)
    (hH : ∀ q ∈ H, valid (S4F : Set (Set α × (α → α → Prop))) q) :
    valid (S4F : Set (Set α × (α → α → Prop))) p :=
  GEN_APPR_VALID S4F_APPR_S4 hprov hH

/-- Soundness of `B` w.r.t. `BFrame` (Theorem 1.6.2(6)). -/
theorem B_CHAR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves BAx H p)
    (hH : ∀ q ∈ H, valid (BFrame : Set (Set α × (α → α → Prop))) q) :
    valid (BFrame : Set (Set α × (α → α → Prop))) p :=
  GEN_CHAR_VALID BFrame_CHAR_B hprov hH

/-- Soundness of `B` w.r.t. `BF` (Theorem 1.6.2(6)). -/
theorem B_APPR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves BAx H p)
    (hH : ∀ q ∈ H, valid (BF : Set (Set α × (α → α → Prop))) q) :
    valid (BF : Set (Set α × (α → α → Prop))) p :=
  GEN_APPR_VALID BF_APPR_B hprov hH

/-- Soundness of `S5` w.r.t. `S5Frame` (Theorem 1.6.2(7)). -/
theorem S5_CHAR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves S5Ax H p)
    (hH : ∀ q ∈ H, valid (S5Frame : Set (Set α × (α → α → Prop))) q) :
    valid (S5Frame : Set (Set α × (α → α → Prop))) p :=
  GEN_CHAR_VALID S5Frame_CHAR_S5 hprov hH

/-- Soundness of `S5` w.r.t. `S5F` (Theorem 1.6.2(7)). -/
theorem S5_APPR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves S5Ax H p)
    (hH : ∀ q ∈ H, valid (S5F : Set (Set α × (α → α → Prop))) q) :
    valid (S5F : Set (Set α × (α → α → Prop))) p :=
  GEN_APPR_VALID S5F_APPR_S5 hprov hH

/-- Soundness of `GL` w.r.t. `TRANSNT` (Theorem 1.6.2(8), Listing 4.14 `GL_TRANSNT_VALID`). -/
theorem GL_CHAR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves GLAx H p)
    (hH : ∀ q ∈ H, valid (TRANSNT : Set (Set α × (α → α → Prop))) q) :
    valid (TRANSNT : Set (Set α × (α → α → Prop))) p :=
  GEN_CHAR_VALID TRANSNT_CHAR_GL hprov hH

/-- Soundness of `GL` w.r.t. `ITF` (Theorem 1.6.2(8)). -/
theorem GL_APPR_VALID {α : Type u} {H : Set Form} {p : Form}
    (hprov : ModProves GLAx H p)
    (hH : ∀ q ∈ H, valid (ITF : Set (Set α × (α → α → Prop))) q) :
    valid (ITF : Set (Set α × (α → α → Prop))) p :=
  GEN_APPR_VALID ITF_APPR_GL hprov hH

/-! ### Soundness for Extended Modal Cube Systems (`modal-Cube.PNG`) -/

private theorem valid_of_holdsIn_ax {α : Type u} {S : Form → Prop}
    {L : Set (Set α × (α → α → Prop))} {H : Set Form} {p : Form}
    (hax : ∀ f ∈ L, ∀ q : Form, S q → holdsIn f.1 f.2 q)
    (hprov : ModProves S H p) (hH : ∀ q ∈ H, valid L q) : valid L p :=
  fun f hf => hprov.holdsIn_of_hyps (hax f hf) (fun q hq => hH q hq f hf)

private theorem holdsIn_K5_ax {α : Type u} {f : Set α × (α → α → Prop)} (hf : f ∈ K5Frame)
    {q : Form} (hq : K5Ax q) : holdsIn f.1 f.2 q := by
  rcases hq with ⟨a, rfl⟩; exact (MODAL_EUCL hf.1.2).mp hf.2 a

private theorem holdsIn_KB_ax {α : Type u} {f : Set α × (α → α → Prop)} (hf : f ∈ KBFrame)
    {q : Form} (hq : KBAx q) : holdsIn f.1 f.2 q := by
  rcases hq with ⟨a, rfl⟩; exact (MODAL_SYM hf.1.2).mp hf.2 a

private theorem holdsIn_DB_ax {α : Type u} {f : Set α × (α → α → Prop)} (hf : f ∈ DBFrame)
    {q : Form} (hq : DBAx q) : holdsIn f.1 f.2 q := by
  rcases hq with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (MODAL_SER hf.1.2).mp hf.2.1 a
  · exact (MODAL_SYM hf.1.2).mp hf.2.2 a

private theorem holdsIn_D4_ax {α : Type u} {f : Set α × (α → α → Prop)} (hf : f ∈ D4Frame)
    {q : Form} (hq : D4Ax q) : holdsIn f.1 f.2 q := by
  rcases hq with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (MODAL_SER hf.1.2).mp hf.2.1 a
  · exact (MODAL_TRANS hf.1.2).mp hf.2.2 a

private theorem holdsIn_D5_ax {α : Type u} {f : Set α × (α → α → Prop)} (hf : f ∈ D5Frame)
    {q : Form} (hq : D5Ax q) : holdsIn f.1 f.2 q := by
  rcases hq with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (MODAL_SER hf.1.2).mp hf.2.1 a
  · exact (MODAL_EUCL hf.1.2).mp hf.2.2 a

private theorem holdsIn_K45_ax {α : Type u} {f : Set α × (α → α → Prop)} (hf : f ∈ K45Frame)
    {q : Form} (hq : K45Ax q) : holdsIn f.1 f.2 q := by
  rcases hq with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (MODAL_TRANS hf.1.2).mp hf.2.1 a
  · exact (MODAL_EUCL hf.1.2).mp hf.2.2 a

private theorem holdsIn_D45_ax {α : Type u} {f : Set α × (α → α → Prop)} (hf : f ∈ D45Frame)
    {q : Form} (hq : D45Ax q) : holdsIn f.1 f.2 q := by
  rcases hq with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (MODAL_SER hf.1.2).mp hf.2.1 a
  · exact (MODAL_TRANS hf.1.2).mp hf.2.2.1 a
  · exact (MODAL_EUCL hf.1.2).mp hf.2.2.2 a

private theorem holdsIn_K4B5_ax {α : Type u} {f : Set α × (α → α → Prop)} (hf : f ∈ K4BFrame)
    {q : Form} (hq : K4B5Ax q) : holdsIn f.1 f.2 q := by
  rcases hq with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (MODAL_TRANS hf.1.2).mp hf.2.1 a
  · exact (MODAL_SYM hf.1.2).mp hf.2.2 a
  · exact (MODAL_EUCL hf.1.2).mp (hf.2.2.isEuclOn_of_isTransOn hf.2.1) a

private theorem holdsIn_S5_cube_ax {α : Type u} {f : Set α × (α → α → Prop)} (hf : f ∈ S5Frame)
    {q : Form} (hq : DAx q ∨ TAx q ∨ K4Ax q ∨ BSchema q ∨ FiveAx q) : holdsIn f.1 f.2 q := by
  rcases hq with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (MODAL_SER hf.1.2).mp hf.2.1.isSerialOn a
  · exact (MODAL_REFL hf.1.2).mp hf.2.1 a
  · exact (MODAL_TRANS hf.1.2).mp (hf.2.1.isTransOn_of_isEuclOn hf.2.2) a
  · exact (MODAL_SYM hf.1.2).mp (hf.2.1.isSymmOn_of_isEuclOn hf.2.2) a
  · exact (MODAL_EUCL hf.1.2).mp hf.2.2 a

theorem K5_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves K5Ax H p)
    (hH : ∀ q ∈ H, valid (K5Frame : Set (Set α × (α → α → Prop))) q) :
    valid (K5Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_K5_ax hf hq) hprov hH
theorem K5_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves K5Ax H p)
    (hH : ∀ q ∈ H, valid (EF : Set (Set α × (α → α → Prop))) q) :
    valid (EF : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_K5_ax hf.1 hq) hprov hH

theorem KB_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves KBAx H p)
    (hH : ∀ q ∈ H, valid (KBFrame : Set (Set α × (α → α → Prop))) q) :
    valid (KBFrame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_KB_ax hf hq) hprov hH
theorem KB_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves KBAx H p)
    (hH : ∀ q ∈ H, valid (SYMF : Set (Set α × (α → α → Prop))) q) :
    valid (SYMF : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_KB_ax hf.1 hq) hprov hH

theorem DB_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves DBAx H p)
    (hH : ∀ q ∈ H, valid (DBFrame : Set (Set α × (α → α → Prop))) q) :
    valid (DBFrame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_DB_ax hf hq) hprov hH
theorem DB_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves DBAx H p)
    (hH : ∀ q ∈ H, valid (DBF : Set (Set α × (α → α → Prop))) q) :
    valid (DBF : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_DB_ax hf.1 hq) hprov hH

theorem D4_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves D4Ax H p)
    (hH : ∀ q ∈ H, valid (D4Frame : Set (Set α × (α → α → Prop))) q) :
    valid (D4Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_D4_ax hf hq) hprov hH
theorem D4_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves D4Ax H p)
    (hH : ∀ q ∈ H, valid (D4F : Set (Set α × (α → α → Prop))) q) :
    valid (D4F : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_D4_ax hf.1 hq) hprov hH

theorem D5_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves D5Ax H p)
    (hH : ∀ q ∈ H, valid (D5Frame : Set (Set α × (α → α → Prop))) q) :
    valid (D5Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_D5_ax hf hq) hprov hH
theorem D5_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves D5Ax H p)
    (hH : ∀ q ∈ H, valid (D5F : Set (Set α × (α → α → Prop))) q) :
    valid (D5F : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_D5_ax hf.1 hq) hprov hH

theorem K45_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves K45Ax H p)
    (hH : ∀ q ∈ H, valid (K45Frame : Set (Set α × (α → α → Prop))) q) :
    valid (K45Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_K45_ax hf hq) hprov hH
theorem K45_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves K45Ax H p)
    (hH : ∀ q ∈ H, valid (K45F : Set (Set α × (α → α → Prop))) q) :
    valid (K45F : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_K45_ax hf.1 hq) hprov hH

theorem D45_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves D45Ax H p)
    (hH : ∀ q ∈ H, valid (D45Frame : Set (Set α × (α → α → Prop))) q) :
    valid (D45Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_D45_ax hf hq) hprov hH
theorem D45_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves D45Ax H p)
    (hH : ∀ q ∈ H, valid (D45F : Set (Set α × (α → α → Prop))) q) :
    valid (D45F : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_D45_ax hf.1 hq) hprov hH

theorem K4B_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves K4BAx H p)
    (hH : ∀ q ∈ H, valid (K4BFrame : Set (Set α × (α → α → Prop))) q) :
    valid (K4BFrame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax
    (fun _ hf _ hq => holdsIn_K4B5_ax hf (hq.elim Or.inl (fun h => Or.inr (Or.inl h)))) hprov hH
theorem K4B_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves K4BAx H p)
    (hH : ∀ q ∈ H, valid (K4BF : Set (Set α × (α → α → Prop))) q) :
    valid (K4BF : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax
    (fun _ hf _ hq => holdsIn_K4B5_ax hf.1 (hq.elim Or.inl (fun h => Or.inr (Or.inl h)))) hprov hH

theorem KB5_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves KB5Ax H p)
    (hH : ∀ q ∈ H, valid (K4BFrame : Set (Set α × (α → α → Prop))) q) :
    valid (K4BFrame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_K4B5_ax hf (Or.inr hq)) hprov hH
theorem KB5_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves KB5Ax H p)
    (hH : ∀ q ∈ H, valid (K4BF : Set (Set α × (α → α → Prop))) q) :
    valid (K4BF : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_K4B5_ax hf.1 (Or.inr hq)) hprov hH

theorem K4B5_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves K4B5Ax H p)
    (hH : ∀ q ∈ H, valid (K4BFrame : Set (Set α × (α → α → Prop))) q) :
    valid (K4BFrame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_K4B5_ax hf hq) hprov hH
theorem K4B5_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves K4B5Ax H p)
    (hH : ∀ q ∈ H, valid (K4BF : Set (Set α × (α → α → Prop))) q) :
    valid (K4BF : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_K4B5_ax hf.1 hq) hprov hH

theorem M5_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves M5Ax H p)
    (hH : ∀ q ∈ H, valid (S5Frame : Set (Set α × (α → α → Prop))) q) :
    valid (S5Frame : Set (Set α × (α → α → Prop))) p :=
  S5_CHAR_VALID hprov hH
theorem M5_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves M5Ax H p)
    (hH : ∀ q ∈ H, valid (S5F : Set (Set α × (α → α → Prop))) q) :
    valid (S5F : Set (Set α × (α → α → Prop))) p :=
  S5_APPR_VALID hprov hH

theorem M45_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves M45Ax H p)
    (hH : ∀ q ∈ H, valid (S5Frame : Set (Set α × (α → α → Prop))) q) :
    valid (S5Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf
    (hq.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr
      (h.elim Or.inl (fun h5 => Or.inr (Or.inr h5))))))) hprov hH
theorem M45_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves M45Ax H p)
    (hH : ∀ q ∈ H, valid (S5F : Set (Set α × (α → α → Prop))) q) :
    valid (S5F : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf.1
    (hq.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr
      (h.elim Or.inl (fun h5 => Or.inr (Or.inr h5))))))) hprov hH

theorem MB5_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves MB5Ax H p)
    (hH : ∀ q ∈ H, valid (S5Frame : Set (Set α × (α → α → Prop))) q) :
    valid (S5Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf
    (hq.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))) hprov hH
theorem MB5_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves MB5Ax H p)
    (hH : ∀ q ∈ H, valid (S5F : Set (Set α × (α → α → Prop))) q) :
    valid (S5F : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf.1
    (hq.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))) hprov hH

theorem M4B5_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves M4B5Ax H p)
    (hH : ∀ q ∈ H, valid (S5Frame : Set (Set α × (α → α → Prop))) q) :
    valid (S5Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf (Or.inr hq)) hprov hH
theorem M4B5_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves M4B5Ax H p)
    (hH : ∀ q ∈ H, valid (S5F : Set (Set α × (α → α → Prop))) q) :
    valid (S5F : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf.1 (Or.inr hq)) hprov hH

theorem DB5_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves DB5Ax H p)
    (hH : ∀ q ∈ H, valid (S5Frame : Set (Set α × (α → α → Prop))) q) :
    valid (S5Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf
    (hq.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h))))) hprov hH
theorem DB5_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves DB5Ax H p)
    (hH : ∀ q ∈ H, valid (S5F : Set (Set α × (α → α → Prop))) q) :
    valid (S5F : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf.1
    (hq.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h))))) hprov hH

theorem D4B_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves D4BAx H p)
    (hH : ∀ q ∈ H, valid (S5Frame : Set (Set α × (α → α → Prop))) q) :
    valid (S5Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf
    (hq.elim Or.inl (fun h => Or.inr (Or.inr
      (h.elim Or.inl (fun hB => Or.inr (Or.inl hB))))))) hprov hH
theorem D4B_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves D4BAx H p)
    (hH : ∀ q ∈ H, valid (S5F : Set (Set α × (α → α → Prop))) q) :
    valid (S5F : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf.1
    (hq.elim Or.inl (fun h => Or.inr (Or.inr
      (h.elim Or.inl (fun hB => Or.inr (Or.inl hB))))))) hprov hH

theorem D4B5_CHAR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves D4B5Ax H p)
    (hH : ∀ q ∈ H, valid (S5Frame : Set (Set α × (α → α → Prop))) q) :
    valid (S5Frame : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf
    (hq.elim Or.inl (fun h => Or.inr (Or.inr h)))) hprov hH
theorem D4B5_APPR_VALID {α : Type u} {H : Set Form} {p : Form} (hprov : ModProves D4B5Ax H p)
    (hH : ∀ q ∈ H, valid (S5F : Set (Set α × (α → α → Prop))) q) :
    valid (S5F : Set (Set α × (α → α → Prop))) p :=
  valid_of_holdsIn_ax (fun _ hf _ hq => holdsIn_S5_cube_ax hf.1
    (hq.elim Or.inl (fun h => Or.inr (Or.inr h)))) hprov hH

/-! ## Section 1.6.1 & Listing 4.15: Theorem 1.6.3 (Consistency) -/

/-- **Theorem 1.6.3 (`GEN_CHAR_CONSISTENT`, Listing 4.15)**:
Any normal modal system `S` whose characteristic frame class `L` is nonempty is consistent. -/
theorem GEN_CHAR_CONSISTENT {α : Type u} {S : Form → Prop}
    {L : Set (Set α × (α → α → Prop))} (hchar : L = CHAR S) (hne : L.Nonempty) :
    ¬ Proves S .bot := by
  intro hbot
  obtain ⟨f, hf⟩ := hne
  have hf_mem := hf
  rw [hchar, mem_CHAR_iff] at hf_mem
  obtain ⟨w, hw⟩ := hf_mem.1.1
  exact GEN_CHAR_VALID hchar hbot (by simp) f hf (fun _ _ => False) w hw

/-- **Theorem 1.6.3 (`GEN_APPR_CONSISTENT`, Listing 4.15)**:
Any normal modal system `S` whose appropriate finite frame class `L` is nonempty is consistent. -/
theorem GEN_APPR_CONSISTENT {α : Type u} {S : Form → Prop}
    {L : Set (Set α × (α → α → Prop))} (happr : L = APPR S) (hne : L.Nonempty) :
    ¬ Proves S .bot := by
  intro hbot
  obtain ⟨f, hf⟩ := hne
  have hf_mem := hf
  rw [happr, mem_APPR_iff] at hf_mem
  obtain ⟨w, hw⟩ := hf_mem.1.1.1
  exact GEN_APPR_VALID happr hbot (by simp) f hf (fun _ _ => False) w hw

/-- Singleton irreflexive frame `({w}, ∅)` belongs to `ITF` (Theorem 1.6.3, Frame `F₁`). -/
theorem singleton_irrefl_mem_ITF {α : Type u} (w : α) :
    (({w} : Set α), fun _ _ : α => False) ∈ (ITF : Set (Set α × (α → α → Prop))) := by
  refine ⟨⟨⟨⟨w, by simp⟩, fun _ _ h => False.elim h⟩, Set.finite_singleton w⟩,
    ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h⟩,
    ⟨fun _ _ h => False.elim h, fun _ _ _ _ _ _ h => False.elim h⟩⟩

/-- Singleton reflexive frame `({w}, {(w, w)})` belongs to `S5F` (Theorem 1.6.3, Frame `F₂`). -/
theorem singleton_refl_mem_S5F {α : Type u} (w : α) :
    (({w} : Set α), fun x y : α => x = w ∧ y = w) ∈ (S5F : Set (Set α × (α → α → Prop))) := by
  have hbin : IsBinaryRelOn (fun x y : α => x = w ∧ y = w) {w} := by
    rintro x y ⟨rfl, rfl⟩
    simp
  refine ⟨⟨⟨⟨w, by simp⟩, hbin⟩, ⟨hbin, ?_⟩, ⟨hbin, ?_⟩⟩, Set.finite_singleton w⟩
  · intro x hx
    simp only [Set.mem_singleton_iff] at hx
    exact ⟨hx, hx⟩
  · intro x _ y _ z _ ⟨_, rfl⟩ ⟨_, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Nonemptiness of all 16 frame classes over any nonempty carrier type `α`. -/
theorem ITF_nonempty {α : Type u} [Nonempty α] :
    (ITF : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨w⟩ := ‹Nonempty α›; ⟨_, singleton_irrefl_mem_ITF w⟩

theorem TRANSNT_nonempty {α : Type u} [Nonempty α] :
    (TRANSNT : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, hf⟩ := ITF_nonempty (α := α)
  rw [← FINITE_EQ_ITF_TRANSNT] at hf
  exact ⟨f, hf.1⟩

theorem S5F_nonempty {α : Type u} [Nonempty α] :
    (S5F : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨w⟩ := ‹Nonempty α›; ⟨_, singleton_refl_mem_S5F w⟩

theorem S5Frame_nonempty {α : Type u} [Nonempty α] :
    (S5Frame : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := S5F_nonempty (α := α); ⟨f, hf.1⟩

theorem BF_nonempty {α : Type u} [Nonempty α] :
    (BF : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, hrefl, heucl⟩, hfin⟩ := S5F_nonempty (α := α)
  exact ⟨f, ⟨hf, hrefl, hrefl.isSymmOn_of_isEuclOn heucl⟩, hfin⟩

theorem BFrame_nonempty {α : Type u} [Nonempty α] :
    (BFrame : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := BF_nonempty (α := α); ⟨f, hf.1⟩

theorem S4F_nonempty {α : Type u} [Nonempty α] :
    (S4F : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, hrefl, heucl⟩, hfin⟩ := S5F_nonempty (α := α)
  exact ⟨f, ⟨hf, hrefl, hrefl.isTransOn_of_isEuclOn heucl⟩, hfin⟩

theorem S4Frame_nonempty {α : Type u} [Nonempty α] :
    (S4Frame : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := S4F_nonempty (α := α); ⟨f, hf.1⟩

theorem TF_nonempty {α : Type u} [Nonempty α] :
    (TF : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, _, htrans⟩, hfin⟩ := S4F_nonempty (α := α)
  exact ⟨f, ⟨hf, htrans⟩, hfin⟩

theorem TRANS_nonempty {α : Type u} [Nonempty α] :
    (TRANS : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := TF_nonempty (α := α); ⟨f, hf.1⟩

theorem RF_nonempty {α : Type u} [Nonempty α] :
    (RF : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, hrefl, _⟩, hfin⟩ := S4F_nonempty (α := α)
  exact ⟨f, ⟨hf, hrefl⟩, hfin⟩

theorem REFL_nonempty {α : Type u} [Nonempty α] :
    (REFL : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := RF_nonempty (α := α); ⟨f, hf.1⟩

theorem SERF_nonempty {α : Type u} [Nonempty α] :
    (SERF : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, hrefl⟩, hfin⟩ := RF_nonempty (α := α)
  exact ⟨f, ⟨hf, hfin⟩, hrefl.isSerialOn⟩

theorem SER_nonempty {α : Type u} [Nonempty α] :
    (SER : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, _⟩, hser⟩ := SERF_nonempty (α := α)
  exact ⟨f, hf, hser⟩

theorem FiniteFrame_nonempty {α : Type u} [Nonempty α] :
    (FiniteFrame : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, hfin, _⟩ := SERF_nonempty (α := α)
  exact ⟨f, hfin⟩

theorem FRAME_nonempty {α : Type u} [Nonempty α] :
    (FRAME : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := FiniteFrame_nonempty (α := α); ⟨f, hf.1⟩

/-- Nonemptiness of the extended Modal Cube frame classes over any nonempty carrier `α`. -/
theorem EF_nonempty {α : Type u} [Nonempty α] :
    (EF : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, _, heucl⟩, hfin⟩ := S5F_nonempty (α := α)
  exact ⟨f, ⟨hf, heucl⟩, hfin⟩

theorem EUCL_nonempty {α : Type u} [Nonempty α] :
    (EUCL : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := EF_nonempty (α := α); ⟨f, hf.1⟩

theorem SYMF_nonempty {α : Type u} [Nonempty α] :
    (SYMF : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, _, hsymm⟩, hfin⟩ := BF_nonempty (α := α)
  exact ⟨f, ⟨hf, hsymm⟩, hfin⟩

theorem SYM_nonempty {α : Type u} [Nonempty α] :
    (SYM : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := SYMF_nonempty (α := α); ⟨f, hf.1⟩

theorem D4F_nonempty {α : Type u} [Nonempty α] :
    (D4F : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, hrefl, htrans⟩, hfin⟩ := S4F_nonempty (α := α)
  exact ⟨f, ⟨hf, hrefl.isSerialOn, htrans⟩, hfin⟩

theorem D4Frame_nonempty {α : Type u} [Nonempty α] :
    (D4Frame : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := D4F_nonempty (α := α); ⟨f, hf.1⟩

theorem D5F_nonempty {α : Type u} [Nonempty α] :
    (D5F : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, hrefl, heucl⟩, hfin⟩ := S5F_nonempty (α := α)
  exact ⟨f, ⟨hf, hrefl.isSerialOn, heucl⟩, hfin⟩

theorem D5Frame_nonempty {α : Type u} [Nonempty α] :
    (D5Frame : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := D5F_nonempty (α := α); ⟨f, hf.1⟩

theorem K45F_nonempty {α : Type u} [Nonempty α] :
    (K45F : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, hrefl, heucl⟩, hfin⟩ := S5F_nonempty (α := α)
  exact ⟨f, ⟨hf, hrefl.isTransOn_of_isEuclOn heucl, heucl⟩, hfin⟩

theorem K45Frame_nonempty {α : Type u} [Nonempty α] :
    (K45Frame : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := K45F_nonempty (α := α); ⟨f, hf.1⟩

theorem D45F_nonempty {α : Type u} [Nonempty α] :
    (D45F : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, hrefl, heucl⟩, hfin⟩ := S5F_nonempty (α := α)
  exact ⟨f, ⟨hf, hrefl.isSerialOn, hrefl.isTransOn_of_isEuclOn heucl, heucl⟩, hfin⟩

theorem D45Frame_nonempty {α : Type u} [Nonempty α] :
    (D45Frame : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := D45F_nonempty (α := α); ⟨f, hf.1⟩

theorem DBF_nonempty {α : Type u} [Nonempty α] :
    (DBF : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, hrefl, hsymm⟩, hfin⟩ := BF_nonempty (α := α)
  exact ⟨f, ⟨hf, hrefl.isSerialOn, hsymm⟩, hfin⟩

theorem DBFrame_nonempty {α : Type u} [Nonempty α] :
    (DBFrame : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := DBF_nonempty (α := α); ⟨f, hf.1⟩

theorem K4BF_nonempty {α : Type u} [Nonempty α] :
    (K4BF : Set (Set α × (α → α → Prop))).Nonempty := by
  obtain ⟨f, ⟨hf, hrefl, heucl⟩, hfin⟩ := S5F_nonempty (α := α)
  exact ⟨f, ⟨hf, hrefl.isTransOn_of_isEuclOn heucl, hrefl.isSymmOn_of_isEuclOn heucl⟩, hfin⟩

theorem K4BFrame_nonempty {α : Type u} [Nonempty α] :
    (K4BFrame : Set (Set α × (α → α → Prop))).Nonempty :=
  let ⟨f, hf⟩ := K4BF_nonempty (α := α); ⟨f, hf.1⟩

/-- Consistency theorems for all 8 HOLMS systems (Theorem 1.6.3, Listing 4.15). -/
theorem K_CONSISTENT : ¬ Proves KAx .bot :=
  GEN_APPR_CONSISTENT (FINITE_FRAME_APPR_K (α := ℕ)) FiniteFrame_nonempty
theorem D_CONSISTENT : ¬ Proves DAx .bot :=
  GEN_APPR_CONSISTENT (SERF_APPR_D (α := ℕ)) SERF_nonempty
theorem T_CONSISTENT : ¬ Proves TAx .bot :=
  GEN_APPR_CONSISTENT (RF_APPR_T (α := ℕ)) RF_nonempty
theorem K4_CONSISTENT : ¬ Proves K4Ax .bot :=
  GEN_APPR_CONSISTENT (TF_APPR_K4 (α := ℕ)) TF_nonempty
theorem S4_CONSISTENT : ¬ Proves S4Ax .bot :=
  GEN_APPR_CONSISTENT (S4F_APPR_S4 (α := ℕ)) S4F_nonempty
theorem B_CONSISTENT : ¬ Proves BAx .bot :=
  GEN_APPR_CONSISTENT (BF_APPR_B (α := ℕ)) BF_nonempty
theorem S5_CONSISTENT : ¬ Proves S5Ax .bot :=
  GEN_APPR_CONSISTENT (S5F_APPR_S5 (α := ℕ)) S5F_nonempty
theorem GL_CONSISTENT : ¬ Proves GLAx .bot :=
  GEN_APPR_CONSISTENT (ITF_APPR_GL (α := ℕ)) ITF_nonempty

private theorem consistent_of_S5_cube_ax {S : Form → Prop}
    (hsub : ∀ q : Form, S q → DAx q ∨ TAx q ∨ K4Ax q ∨ BSchema q ∨ FiveAx q) :
    ¬ Proves S .bot := fun hbot =>
  hbot.holdsIn_of_hyps
    (fun _ hq => holdsIn_S5_cube_ax (singleton_refl_mem_S5F (0 : ℕ)).1 (hsub _ hq))
    (by simp) (fun _ _ => False) 0 (by simp)

/-- Consistency theorems for all 17 extended Modal Cube systems (`modal-Cube.PNG`). -/
theorem K5_CONSISTENT : ¬ Proves K5Ax .bot :=
  consistent_of_S5_cube_ax (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))
theorem KB_CONSISTENT : ¬ Proves KBAx .bot :=
  consistent_of_S5_cube_ax (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h))))
theorem DB_CONSISTENT : ¬ Proves DBAx .bot :=
  consistent_of_S5_cube_ax
    (fun _ h => h.elim Or.inl (fun hB => Or.inr (Or.inr (Or.inr (Or.inl hB)))))
theorem D4_CONSISTENT : ¬ Proves D4Ax .bot :=
  consistent_of_S5_cube_ax (fun _ h => h.elim Or.inl (fun h4 => Or.inr (Or.inr (Or.inl h4))))
theorem D5_CONSISTENT : ¬ Proves D5Ax .bot :=
  consistent_of_S5_cube_ax
    (fun _ h => h.elim Or.inl (fun h5 => Or.inr (Or.inr (Or.inr (Or.inr h5)))))
theorem K45_CONSISTENT : ¬ Proves K45Ax .bot :=
  consistent_of_S5_cube_ax
    (fun _ h => Or.inr (Or.inr (h.elim Or.inl (fun h5 => Or.inr (Or.inr h5)))))
theorem D45_CONSISTENT : ¬ Proves D45Ax .bot :=
  consistent_of_S5_cube_ax
    (fun _ h => h.elim Or.inl (fun h' => Or.inr (Or.inr
      (h'.elim Or.inl (fun h5 => Or.inr (Or.inr h5))))))
theorem K4B_CONSISTENT : ¬ Proves K4BAx .bot :=
  consistent_of_S5_cube_ax
    (fun _ h => Or.inr (Or.inr (h.elim Or.inl (fun hB => Or.inr (Or.inl hB)))))
theorem KB5_CONSISTENT : ¬ Proves KB5Ax .bot :=
  consistent_of_S5_cube_ax (fun _ h => Or.inr (Or.inr (Or.inr h)))
theorem K4B5_CONSISTENT : ¬ Proves K4B5Ax .bot :=
  consistent_of_S5_cube_ax (fun _ h => Or.inr (Or.inr h))
theorem M5_CONSISTENT : ¬ Proves M5Ax .bot := S5_CONSISTENT
theorem M45_CONSISTENT : ¬ Proves M45Ax .bot :=
  consistent_of_S5_cube_ax
    (fun _ h => h.elim (fun hT => Or.inr (Or.inl hT))
      (fun h' => Or.inr (Or.inr (h'.elim Or.inl (fun h5 => Or.inr (Or.inr h5))))))
theorem MB5_CONSISTENT : ¬ Proves MB5Ax .bot :=
  consistent_of_S5_cube_ax
    (fun _ h => h.elim (fun hT => Or.inr (Or.inl hT)) (fun h' => Or.inr (Or.inr (Or.inr h'))))
theorem M4B5_CONSISTENT : ¬ Proves M4B5Ax .bot :=
  consistent_of_S5_cube_ax (fun _ h => Or.inr h)
theorem DB5_CONSISTENT : ¬ Proves DB5Ax .bot :=
  consistent_of_S5_cube_ax (fun _ h => h.elim Or.inl (fun h' => Or.inr (Or.inr (Or.inr h'))))
theorem D4B_CONSISTENT : ¬ Proves D4BAx .bot :=
  consistent_of_S5_cube_ax
    (fun _ h => h.elim Or.inl (fun h' => Or.inr (Or.inr
      (h'.elim Or.inl (fun hB => Or.inr (Or.inl hB))))))
theorem D4B5_CONSISTENT : ¬ Proves D4B5Ax .bot :=
  consistent_of_S5_cube_ax (fun _ h => h.elim Or.inl (fun h' => Or.inr (Or.inr h')))

/-! ## Section 1.4 & Figures 1.1–1.2 (`modal-Cube.PNG`): Inclusions and Cube Collapse -/

/-- Reflexivity of `Extends`. -/
theorem Extends.refl (S : Form → Prop) : Extends S S := fun _ hp => hp

/-- Transitivity of `Extends`. -/
theorem Extends.trans {S₁ S₂ S₃ : Form → Prop}
    (h₁₂ : Extends S₁ S₂) (h₂₃ : Extends S₂ S₃) : Extends S₁ S₃ :=
  fun p hp => h₂₃ p (h₁₂ p hp)

/-- Axiom-reduction criterion for `Extends`. -/
theorem Extends.of_axiom_proves {S₁ S₂ : Form → Prop}
    (h : ∀ q : Form, S₁ q → Proves S₂ q) : Extends S₁ S₂ :=
  fun _ hp => MODPROVES_MONO_PROVES h hp

theorem K_sub_all (S : Form → Prop) : Extends KAx S :=
  Extends.of_axiom_proves (fun _ hq => False.elim hq)

theorem K_sub_D : Extends KAx DAx := K_sub_all DAx
theorem K_sub_T : Extends KAx TAx := K_sub_all TAx
theorem K_sub_K4 : Extends KAx K4Ax := K_sub_all K4Ax
theorem K_sub_GL : Extends KAx GLAx := K_sub_all GLAx
theorem T_sub_S4 : Extends TAx S4Ax := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inl h) hp
theorem K4_sub_S4 : Extends K4Ax S4Ax := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inr h) hp
theorem T_sub_B : Extends TAx BAx := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inl h) hp
theorem T_sub_S5 : Extends TAx S5Ax := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inl h) hp

/-- **Lemma 1.4.1 (`GL_schema_4`, Section 1.4 & Section 4.3.3, Listing 4.9)**:
In `GL`, the transitivity schema `□p → □□p` is provable for every formula `p`. -/
theorem GL_schema_4 (p : Form) : Proves GLAx (.imp (.box p) (.box (.box p))) := by
  have h1 : Proves GLAx (.imp (.box (.and (.box p) p)) (.box (.box p))) :=
    MLK_imp_box (MLK_and_left_th (.box p) p)
  have h2 : Proves GLAx (.imp (.box (.and (.box p) p)) (.box p)) :=
    MLK_imp_box (MLK_and_right_th (.box p) p)
  have h3 : Proves GLAx (.imp p (.imp (.box (.and (.box p) p)) (.and (.box p) p))) := by
    have hth : Proves GLAx
        (.imp (.imp (.box (.and (.box p) p)) (.box p))
          (.imp p (.imp (.box (.and (.box p) p)) (.and (.box p) p)))) := by
      apply Proves.of_isPropTautology
      intro v
      simp only [evalProp_imp, evalProp_and, evalProp_box]
      cases evalProp v p <;> cases v (.box p) <;> cases v (.box (.and (.box p) p)) <;> rfl
    exact .mp hth h2
  have h4 : Proves GLAx (.imp (.box p) (.box (.imp (.box (.and (.box p) p)) (.and (.box p) p)))) :=
    MLK_imp_box h3
  have h5 : Proves GLAx
      (.imp (.box (.imp (.box (.and (.box p) p)) (.and (.box p) p)))
        (.box (.and (.box p) p))) :=
    .sysAxiom ⟨.and (.box p) p, rfl⟩
  exact MLK_imp_trans (MLK_imp_trans h4 h5) h1

/-- **Lemma 1.4.1 (`K4_sub_GL`, Figure 1.2)**: `K4 ⊆ GL`. -/
theorem K4_sub_GL : Extends K4Ax GLAx := by
  refine Extends.of_axiom_proves ?_
  rintro _ ⟨p, rfl⟩
  exact GL_schema_4 p

/-- **Lemma 1.4.2 (`D_in_T`)**: `□p → ◇p` is provable in `T`. -/
theorem D_in_T (p : Form) : Proves TAx (.imp (.box p) (Form.diam p)) := by
  have h1 : Proves TAx (.imp (.box p) p) := .sysAxiom ⟨p, rfl⟩
  have h2 : Proves TAx (.imp (.box (.neg p)) (.neg p)) := .sysAxiom ⟨.neg p, rfl⟩
  have h3 : Proves TAx (.imp p (.neg (.box (.neg p)))) := by
    have hth : Proves TAx (.imp (.imp (.box (.neg p)) (.neg p))
        (.imp p (.neg (.box (.neg p))))) := by
      apply Proves.of_isPropTautology
      intro v
      simp only [evalProp_imp, evalProp_neg, evalProp_box]
      cases evalProp v p <;> cases v (.box (.neg p)) <;> rfl
    exact .mp hth h2
  exact MLK_imp_trans h1 h3

/-- **Lemma 1.4.2 (`D_sub_T`, Figure 1.2)**: `D ⊆ T`. -/
theorem D_sub_T : Extends DAx TAx := by
  refine Extends.of_axiom_proves ?_
  rintro _ ⟨p, rfl⟩
  exact D_in_T p

/-- **Lemma 1.4.3 (`B_in_S5`)**: symmetry schema `p → □◇p` is provable in `S5`. -/
theorem B_in_S5 (p : Form) : Proves S5Ax (.imp p (.box (Form.diam p))) := by
  have h1 : Proves S5Ax (.imp (.box (.neg p)) (.neg p)) :=
    .sysAxiom (Or.inl ⟨.neg p, rfl⟩)
  have h2 : Proves S5Ax (.imp p (Form.diam p)) := by
    have hth : Proves S5Ax (.imp (.imp (.box (.neg p)) (.neg p))
        (.imp p (.neg (.box (.neg p))))) := by
      apply Proves.of_isPropTautology
      intro v
      simp only [evalProp_imp, evalProp_neg, evalProp_box]
      cases evalProp v p <;> cases v (.box (.neg p)) <;> rfl
    exact .mp hth h1
  have h4 : Proves S5Ax (.imp (Form.diam p) (.box (Form.diam p))) :=
    .sysAxiom (Or.inr ⟨p, rfl⟩)
  exact MLK_imp_trans h2 h4

/-- **Lemma 1.4.3 (`B_sub_S5`, Figure 1.2)**: `B ⊆ S5`. -/
theorem B_sub_S5 : Extends BAx S5Ax := by
  refine Extends.of_axiom_proves ?_
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · exact .sysAxiom (Or.inl ⟨p, rfl⟩)
  · exact B_in_S5 p

/-- Dual of schema `B` in `S5`: `[S5Ax . ∅ |~ ◇□p → p]`. -/
theorem diam_box_imp_in_S5 (p : Form) : Proves S5Ax (.imp (Form.diam (.box p)) p) := by
  have hb : Proves S5Ax (.imp (.neg p) (.box (Form.diam (.neg p)))) := B_in_S5 (.neg p)
  have hbox_dne : Proves S5Ax (.iff (.box (.neg (.neg p))) (.box p)) :=
    MLK_iff_box (MLK_not_not_iff p)
  have hdiam_eq : Proves S5Ax (.iff (Form.diam (.neg p)) (.neg (.box p))) :=
    MLK_iff_neg hbox_dne
  have hbox_diam : Proves S5Ax (.iff (.box (Form.diam (.neg p))) (.box (.neg (.box p)))) :=
    MLK_iff_box hdiam_eq
  have himp : Proves S5Ax (.imp (.neg p) (.box (.neg (.box p)))) :=
    MLK_imp_trans hb (MLK_iff_imp1 hbox_diam)
  have hth : Proves S5Ax
      (.imp (.imp (.neg p) (.box (.neg (.box p)))) (.imp (.neg (.box (.neg (.box p)))) p)) := by
    apply Proves.of_isPropTautology
    intro v
    simp only [evalProp_imp, evalProp_neg, evalProp_box]
    cases evalProp v p <;> cases v (.box (.neg (.box p))) <;> rfl
  exact .mp hth himp

/-- Transitivity schema `4` (`□p → □□p`) is provable in `S5` (Figure 1.2, `modal-Cube.PNG`). -/
theorem K4_in_S5 (p : Form) : Proves S5Ax (.imp (.box p) (.box (.box p))) := by
  have h1 : Proves S5Ax (.imp (.box (.neg (.box p))) (.neg (.box p))) :=
    .sysAxiom (Or.inl ⟨.neg (.box p), rfl⟩)
  have hA : Proves S5Ax (.imp (.box p) (Form.diam (.box p))) := by
    have hth : Proves S5Ax
        (.imp (.imp (.box (.neg (.box p))) (.neg (.box p)))
          (.imp (.box p) (.neg (.box (.neg (.box p)))))) := by
      apply Proves.of_isPropTautology
      intro v
      simp only [evalProp_imp, evalProp_neg, evalProp_box]
      cases v (.box p) <;> cases v (.box (.neg (.box p))) <;> rfl
    exact .mp hth h1
  have hB : Proves S5Ax (.imp (Form.diam (.box p)) (.box (Form.diam (.box p)))) :=
    .sysAxiom (Or.inr ⟨.box p, rfl⟩)
  have hC : Proves S5Ax (.imp (.box (Form.diam (.box p))) (.box (.box (Form.diam (.box p))))) :=
    MLK_imp_box hB
  have hD : Proves S5Ax (.imp (.box (.box (Form.diam (.box p)))) (.box (.box p))) :=
    MLK_imp_box (MLK_imp_box (diam_box_imp_in_S5 p))
  exact MLK_imp_trans (MLK_imp_trans (MLK_imp_trans hA hB) hC) hD

/-- Logic `S5` extends `S4` (`S4 ⊆ S5`, Figure 1.2). -/
theorem S4_sub_S5 : Extends S4Ax S5Ax := by
  refine Extends.of_axiom_proves ?_
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · exact .sysAxiom (Or.inl ⟨p, rfl⟩)
  · exact K4_in_S5 p

/-- Modal cube equivalence `M4B = S5` (`modal-Cube.PNG` top-right legend): the axioms of
`M4B` (`TAx ∪ K4Ax ∪ BSchema`) prove axiom `5`, hence yield the exact same theorems as `S5`. -/
theorem M4B_iff_S5 (p : Form) :
    Proves (fun q => TAx q ∨ K4Ax q ∨ BSchema q) p ↔ Proves S5Ax p := by
  constructor
  · refine Extends.of_axiom_proves ?_ p
    rintro q (hT | h4 | hB)
    · exact .sysAxiom (Or.inl hT)
    · rcases h4 with ⟨a, rfl⟩; exact K4_in_S5 a
    · rcases hB with ⟨a, rfl⟩; exact B_in_S5 a
  · refine Extends.of_axiom_proves ?_ p
    rintro q (hT | ⟨a, rfl⟩)
    · exact .sysAxiom (Or.inl hT)
    · have hB : Proves (fun r => TAx r ∨ K4Ax r ∨ BSchema r)
          (.imp (Form.diam a) (.box (Form.diam (Form.diam a)))) :=
        .sysAxiom (Or.inr (Or.inr ⟨Form.diam a, rfl⟩))
      have h4 : Proves (fun r => TAx r ∨ K4Ax r ∨ BSchema r)
          (.imp (.box (.neg a)) (.box (.box (.neg a)))) :=
        .sysAxiom (Or.inr (Or.inl ⟨.neg a, rfl⟩))
      have hdiam2 : Proves (fun r => TAx r ∨ K4Ax r ∨ BSchema r)
          (.imp (Form.diam (Form.diam a)) (Form.diam a)) := by
        have hbox : Proves (fun r => TAx r ∨ K4Ax r ∨ BSchema r)
            (.imp (.box (.neg a)) (.box (.neg (Form.diam a)))) := by
          have hdne : Proves (fun r => TAx r ∨ K4Ax r ∨ BSchema r)
              (.imp (.box (.neg a)) (.neg (Form.diam a))) := by
            have hth : Proves (fun r => TAx r ∨ K4Ax r ∨ BSchema r)
                (.imp (.box (.neg a)) (.neg (.neg (.box (.neg a))))) :=
              MLK_imp_not_not_th (.box (.neg a))
            exact hth
          exact MLK_imp_trans h4 (MLK_imp_box hdne)
        have hth : Proves (fun r => TAx r ∨ K4Ax r ∨ BSchema r)
            (.imp (.imp (.box (.neg a)) (.box (.neg (Form.diam a))))
              (.imp (Form.diam (Form.diam a)) (Form.diam a))) := by
          apply Proves.of_isPropTautology
          intro v
          simp only [evalProp_imp, evalProp_neg, evalProp_box, Form.diam_def]
          cases v (.box (.neg a)) <;> cases v (.box (.neg (Form.neg (.box (.neg a))))) <;> rfl
        exact .mp hth hbox
      exact MLK_imp_trans hB (MLK_imp_box hdiam2)

/-- Schema `5` (`◇p → □◇p`) is provable in `K4B` (`modal-Cube.PNG`). -/
theorem Five_in_K4B (a : Form) : Proves K4BAx (.imp (Form.diam a) (.box (Form.diam a))) := by
  have hB : Proves K4BAx (.imp (Form.diam a) (.box (Form.diam (Form.diam a)))) :=
    .sysAxiom (Or.inr ⟨Form.diam a, rfl⟩)
  have h4 : Proves K4BAx (.imp (.box (.neg a)) (.box (.box (.neg a)))) :=
    .sysAxiom (Or.inl ⟨.neg a, rfl⟩)
  have hbox : Proves K4BAx (.imp (.box (.neg a)) (.box (.neg (Form.diam a)))) :=
    MLK_imp_trans h4 (MLK_imp_box (MLK_imp_not_not_th (.box (.neg a))))
  have hth : Proves K4BAx (.imp (.imp (.box (.neg a)) (.box (.neg (Form.diam a))))
      (.imp (Form.diam (Form.diam a)) (Form.diam a))) := by
    apply Proves.of_isPropTautology; intro v
    simp only [evalProp_imp, evalProp_neg, evalProp_box, Form.diam_def]
    cases v (.box (.neg a)) <;> cases v (.box (.neg (Form.neg (.box (.neg a))))) <;> rfl
  exact MLK_imp_trans hB (MLK_imp_box (.mp hth hbox))

/-- Schema `4` (`□p → □□p`) is provable in `KB5` (`modal-Cube.PNG`). -/
theorem K4_in_KB5 (a : Form) : Proves KB5Ax (.imp (.box a) (.box (.box a))) := by
  have hB : Proves KB5Ax (.imp (.box a) (.box (Form.diam (.box a)))) :=
    .sysAxiom (Or.inl ⟨.box a, rfl⟩)
  have h5 : Proves KB5Ax (.imp (Form.diam (.neg a)) (.box (Form.diam (.neg a)))) :=
    .sysAxiom (Or.inr ⟨.neg a, rfl⟩)
  have hdiam_eq : Proves KB5Ax (.iff (Form.diam (.neg a)) (.neg (.box a))) :=
    MLK_iff_neg (MLK_iff_box (MLK_not_not_iff a))
  have hneg_box : Proves KB5Ax (.imp (.neg (.box a)) (.box (.neg (.box a)))) :=
    MLK_imp_trans (MLK_imp_trans (MLK_iff_imp2 hdiam_eq) h5) (MLK_iff_imp1 (MLK_iff_box hdiam_eq))
  have hth : Proves KB5Ax (.imp (.imp (.neg (.box a)) (.box (.neg (.box a))))
      (.imp (Form.diam (.box a)) (.box a))) := by
    apply Proves.of_isPropTautology; intro v
    simp only [evalProp_imp, evalProp_neg, evalProp_box, Form.diam_def]
    cases v (.box a) <;> cases v (.box (.neg (.box a))) <;> rfl
  exact MLK_imp_trans hB (MLK_imp_box (.mp hth hneg_box))

/-- Reflexivity schema `T` (`□p → p`) is provable in `D4B` (`modal-Cube.PNG`). -/
theorem T_in_D4B (a : Form) : Proves D4BAx (.imp (.box a) a) := by
  have h4 : Proves D4BAx (.imp (.box a) (.box (.box a))) := .sysAxiom (Or.inr (Or.inl ⟨a, rfl⟩))
  have hD : Proves D4BAx (.imp (.box (.box a)) (Form.diam (.box a))) :=
    .sysAxiom (Or.inl ⟨.box a, rfl⟩)
  have hb : Proves D4BAx (.imp (.neg a) (.box (Form.diam (.neg a)))) :=
    .sysAxiom (Or.inr (Or.inr ⟨.neg a, rfl⟩))
  have hdiam_eq : Proves D4BAx (.iff (Form.diam (.neg a)) (.neg (.box a))) :=
    MLK_iff_neg (MLK_iff_box (MLK_not_not_iff a))
  have himp : Proves D4BAx (.imp (.neg a) (.box (.neg (.box a)))) :=
    MLK_imp_trans hb (MLK_iff_imp1 (MLK_iff_box hdiam_eq))
  have hth : Proves D4BAx (.imp (.imp (.neg a) (.box (.neg (.box a))))
      (.imp (Form.diam (.box a)) a)) := by
    apply Proves.of_isPropTautology; intro v
    simp only [evalProp_imp, evalProp_neg, evalProp_box, Form.diam_def]
    cases evalProp v a <;> cases v (.box (.neg (.box a))) <;> rfl
  exact MLK_imp_trans (MLK_imp_trans h4 hD) (.mp hth himp)

/-- Modal Cube syntactic equivalences and collapses (`modal-Cube.PNG`). -/
theorem M_iff_T (p : Form) : Proves MAx p ↔ Proves TAx p := Iff.rfl

theorem MB_iff_B (p : Form) : Proves (fun q => MAx q ∨ BSchema q) p ↔ Proves BAx p := Iff.rfl

theorem M4_iff_S4 (p : Form) : Proves (fun q => MAx q ∨ K4Ax q) p ↔ Proves S4Ax p := Iff.rfl

theorem KB5_iff_K4B (p : Form) : Proves KB5Ax p ↔ Proves K4BAx p := by
  constructor
  · refine Extends.of_axiom_proves ?_ p
    rintro _ (hB | ⟨a, rfl⟩)
    · exact .sysAxiom (Or.inr hB)
    · exact Five_in_K4B a
  · refine Extends.of_axiom_proves ?_ p
    rintro _ (⟨a, rfl⟩ | hB)
    · exact K4_in_KB5 a
    · exact .sysAxiom (Or.inl hB)

theorem K4B5_iff_K4B (p : Form) : Proves K4B5Ax p ↔ Proves K4BAx p := by
  constructor
  · refine Extends.of_axiom_proves ?_ p
    rintro _ (h4 | hB | ⟨a, rfl⟩)
    · exact .sysAxiom (Or.inl h4)
    · exact .sysAxiom (Or.inr hB)
    · exact Five_in_K4B a
  · exact MODPROVES_MONO_AX (fun _ h => h.elim Or.inl (fun hB => Or.inr (Or.inl hB)))

theorem M5_iff_S5 (p : Form) : Proves M5Ax p ↔ Proves S5Ax p := Iff.rfl

private theorem extends_S5_of_cube_ax {S : Form → Prop}
    (h : ∀ q : Form, S q → DAx q ∨ TAx q ∨ K4Ax q ∨ BSchema q ∨ FiveAx q) : Extends S S5Ax := by
  refine Extends.of_axiom_proves ?_
  intro q hq
  rcases h q hq with ⟨a, rfl⟩ | hT | ⟨a, rfl⟩ | ⟨a, rfl⟩ | h5
  · exact T_sub_S5 _ (D_in_T a)
  · exact .sysAxiom (Or.inl hT)
  · exact K4_in_S5 a
  · exact B_in_S5 a
  · exact .sysAxiom (Or.inr h5)

theorem M45_iff_S5 (p : Form) : Proves M45Ax p ↔ Proves S5Ax p :=
  ⟨extends_S5_of_cube_ax (fun _ h => h.elim (fun hT => Or.inr (Or.inl hT))
    (fun h' => Or.inr (Or.inr (h'.elim Or.inl (fun h5 => Or.inr (Or.inr h5)))))) p,
   MODPROVES_MONO_AX (fun _ h => h.elim Or.inl (fun h5 => Or.inr (Or.inr h5)))⟩

theorem MB5_iff_S5 (p : Form) : Proves MB5Ax p ↔ Proves S5Ax p :=
  ⟨extends_S5_of_cube_ax (fun _ h => h.elim (fun hT => Or.inr (Or.inl hT))
    (fun h' => Or.inr (Or.inr (Or.inr h')))) p,
   MODPROVES_MONO_AX (fun _ h => h.elim Or.inl (fun h5 => Or.inr (Or.inr h5)))⟩

theorem M4B5_iff_S5 (p : Form) : Proves M4B5Ax p ↔ Proves S5Ax p :=
  ⟨extends_S5_of_cube_ax (fun _ h => Or.inr h) p,
   MODPROVES_MONO_AX (fun _ h => h.elim Or.inl (fun h5 => Or.inr (Or.inr (Or.inr h5))))⟩

theorem D4B_iff_S5 (p : Form) : Proves D4BAx p ↔ Proves S5Ax p := by
  constructor
  · exact extends_S5_of_cube_ax (fun _ h => h.elim Or.inl
      (fun h' => Or.inr (Or.inr (h'.elim Or.inl (fun hB => Or.inr (Or.inl hB)))))) p
  · refine Extends.of_axiom_proves ?_ p
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact T_in_D4B a
    · exact MODPROVES_MONO_AX (fun _ h => Or.inr h) (Five_in_K4B a)

theorem D4B5_iff_S5 (p : Form) : Proves D4B5Ax p ↔ Proves S5Ax p :=
  ⟨extends_S5_of_cube_ax (fun _ h => h.elim Or.inl (fun h' => Or.inr (Or.inr h'))) p,
   fun hp => MODPROVES_MONO_AX (fun _ h => h.elim Or.inl
     (fun h' => Or.inr (h'.elim Or.inl (fun hB => Or.inr (Or.inl hB))))) ((D4B_iff_S5 p).mpr hp)⟩

theorem DB5_iff_S5 (p : Form) : Proves DB5Ax p ↔ Proves S5Ax p := by
  constructor
  · exact extends_S5_of_cube_ax (fun _ h => h.elim Or.inl
      (fun h' => Or.inr (Or.inr (Or.inr h')))) p
  · intro hp
    have hD4B : Proves D4BAx p := (D4B_iff_S5 p).mpr hp
    refine Extends.of_axiom_proves ?_ p hD4B
    rintro _ (hD | ⟨a, rfl⟩ | hB)
    · exact .sysAxiom (Or.inl hD)
    · exact MODPROVES_MONO_AX (fun _ h => Or.inr h) (K4_in_KB5 a)
    · exact .sysAxiom (Or.inr (Or.inl hB))

/-- Additional `Extends` inclusions across the Modal Cube (`modal-Cube.PNG`). -/
theorem K_sub_B : Extends KAx BAx := K_sub_all BAx
theorem K_sub_S4 : Extends KAx S4Ax := K_sub_all S4Ax
theorem K_sub_S5 : Extends KAx S5Ax := K_sub_all S5Ax
theorem K_sub_KB : Extends KAx KBAx := K_sub_all KBAx
theorem K_sub_K5 : Extends KAx K5Ax := K_sub_all K5Ax
theorem D_sub_S4 : Extends DAx S4Ax := D_sub_T.trans T_sub_S4
theorem D_sub_B : Extends DAx BAx := D_sub_T.trans T_sub_B
theorem D_sub_S5 : Extends DAx S5Ax := D_sub_T.trans T_sub_S5
theorem KB_sub_DB : Extends KBAx DBAx := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inr h) hp
theorem DB_sub_B : Extends DBAx BAx := Extends.of_axiom_proves fun _ h =>
  h.elim (fun ⟨a, ha⟩ => ha ▸ T_sub_B _ (D_in_T a)) (fun hB => .sysAxiom (Or.inr hB))
theorem K4_sub_D4 : Extends K4Ax D4Ax := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inr h) hp
theorem D4_sub_S4 : Extends D4Ax S4Ax := Extends.of_axiom_proves fun _ h =>
  h.elim (fun ⟨a, ha⟩ => ha ▸ T_sub_S4 _ (D_in_T a)) (fun h4 => .sysAxiom (Or.inr h4))
theorem D_sub_D4 : Extends DAx D4Ax := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inl h) hp
theorem D_sub_D5 : Extends DAx D5Ax := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inl h) hp
theorem K5_sub_D5 : Extends K5Ax D5Ax := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inr h) hp
theorem K4_sub_K45 : Extends K4Ax K45Ax := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inl h) hp
theorem K5_sub_K45 : Extends K5Ax K45Ax := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inr h) hp
theorem D4_sub_D45 : Extends D4Ax D45Ax := fun _ hp =>
  MODPROVES_MONO_AX (fun _ h => h.elim Or.inl (fun h4 => Or.inr (Or.inl h4))) hp
theorem D5_sub_D45 : Extends D5Ax D45Ax := fun _ hp =>
  MODPROVES_MONO_AX (fun _ h => h.elim Or.inl (fun h5 => Or.inr (Or.inr h5))) hp
theorem K45_sub_D45 : Extends K45Ax D45Ax := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inr h) hp
theorem KB_sub_K4B : Extends KBAx K4BAx := fun _ hp => MODPROVES_MONO_AX (fun _ h => Or.inr h) hp
theorem K4B_sub_S5 : Extends K4BAx S5Ax :=
  extends_S5_of_cube_ax (fun _ h => Or.inr (Or.inr (h.elim Or.inl (fun hB => Or.inr (Or.inl hB)))))
theorem D45_sub_S5 : Extends D45Ax S5Ax := extends_S5_of_cube_ax (fun _ h => h.elim Or.inl
  (fun h' => Or.inr (Or.inr (h'.elim Or.inl (fun h5 => Or.inr (Or.inr h5))))))

/-! ## Section 1.6.1, Remark 6: Separations, Proper Inclusions, and Lemma 1.4.3 Counterexample -/

theorem not_proves_K_D :
    ¬ Proves KAx (.imp (.box (.atom "a")) (Form.diam (.atom "a"))) := by
  intro hp
  have hf := singleton_irrefl_mem_ITF (0 : ℕ)
  have hvalid := K_CHAR_VALID hp (by simp) _ hf.1.1
  have hser := (isSerialOn_iff_holdsIn_DAx hf.1.1.2 "a").mpr hvalid
  obtain ⟨y, _, hy⟩ := hser.2 0 (by simp)
  exact hy

theorem not_proves_D_T :
    ¬ Proves DAx (.imp (.box (.atom "a")) (.atom "a")) := by
  intro hp
  let W : Set Bool := Set.univ
  let R : Bool → Bool → Prop := fun x y => y = !x
  have hbin : IsBinaryRelOn R W := fun _ _ _ => ⟨trivial, trivial⟩
  have hser : (W, R) ∈ SER := ⟨⟨⟨true, trivial⟩, hbin⟩, hbin, fun x _ => ⟨!x, trivial, rfl⟩⟩
  have hvalid := D_CHAR_VALID hp (by simp) _ hser
  have hrefl := (isReflOn_iff_holdsIn_TAx hbin "a").mpr hvalid
  exact Bool.noConfusion (hrefl.2 true trivial)

/-- Three-element reflexive, symmetric, non-transitive counterframe on `Fin 3` (Remark 6). -/
theorem fin3_refl_symm_not_trans :
    let W : Set (Fin 3) := Set.univ
    let R : Fin 3 → Fin 3 → Prop := fun x y => ¬ (x = 0 ∧ y = 2) ∧ ¬ (x = 2 ∧ y = 0)
    (W, R) ∈ BFrame ∧ ¬ IsTransOn R W := by
  dsimp only
  have hbin : IsBinaryRelOn (fun x y : Fin 3 => ¬ (x = 0 ∧ y = 2) ∧ ¬ (x = 2 ∧ y = 0))
      Set.univ := fun _ _ _ => ⟨trivial, trivial⟩
  refine ⟨⟨⟨⟨0, trivial⟩, hbin⟩, ⟨hbin, ?_⟩, ⟨hbin, ?_⟩⟩, ?_⟩
  · intro x _
    refine ⟨?_, ?_⟩ <;> · rintro ⟨rfl, h⟩; exact absurd h (by decide)
  · intro x _ y _ ⟨h1, h2⟩
    exact ⟨fun ⟨hy, hx⟩ => h2 ⟨hx, hy⟩, fun ⟨hy, hx⟩ => h1 ⟨hx, hy⟩⟩
  · intro htrans
    have h01 : ¬ ((0 : Fin 3) = 0 ∧ (1 : Fin 3) = 2) ∧ ¬ ((0 : Fin 3) = 2 ∧ (1 : Fin 3) = 0) := by
      decide
    have h12 : ¬ ((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 2) ∧ ¬ ((1 : Fin 3) = 2 ∧ (2 : Fin 3) = 0) := by
      decide
    exact (htrans.2 0 trivial 1 trivial 2 trivial h01 h12).1 ⟨rfl, rfl⟩

theorem not_proves_B_K4 :
    ¬ Proves BAx (.imp (.box (.atom "a")) (.box (.box (.atom "a")))) := by
  intro hp
  obtain ⟨hB, hntrans⟩ := fin3_refl_symm_not_trans
  exact hntrans ((isTransOn_iff_holdsIn_K4Ax hB.1.2 "a").mpr (B_CHAR_VALID hp (by simp) _ hB))

theorem not_proves_T_K4 :
    ¬ Proves TAx (.imp (.box (.atom "a")) (.box (.box (.atom "a")))) := by
  intro hp
  obtain ⟨hB, hntrans⟩ := fin3_refl_symm_not_trans
  exact hntrans ((isTransOn_iff_holdsIn_K4Ax hB.1.2 "a").mpr
    (T_CHAR_VALID hp (by simp) _ ⟨hB.1, hB.2.1⟩))

theorem not_proves_K_K4 :
    ¬ Proves KAx (.imp (.box (.atom "a")) (.box (.box (.atom "a")))) := by
  intro hp
  obtain ⟨hB, hntrans⟩ := fin3_refl_symm_not_trans
  exact hntrans ((isTransOn_iff_holdsIn_K4Ax hB.1.2 "a").mpr (K_CHAR_VALID hp (by simp) _ hB.1))

theorem not_proves_GL_T :
    ¬ Proves GLAx (.imp (.box (.atom "a")) (.atom "a")) := by
  intro hp
  have hf := singleton_irrefl_mem_ITF (0 : ℕ)
  exact ((isReflOn_iff_holdsIn_TAx hf.1.1.2 "a").mpr (GL_APPR_VALID hp (by simp) _ hf)).2 0
    (by simp)

theorem not_proves_GL_D :
    ¬ Proves GLAx (.imp (.box (.atom "a")) (Form.diam (.atom "a"))) := by
  intro hp
  have hf := singleton_irrefl_mem_ITF (0 : ℕ)
  obtain ⟨y, _, hy⟩ := ((isSerialOn_iff_holdsIn_DAx hf.1.1.2 "a").mpr
    (GL_APPR_VALID hp (by simp) _ hf)).2 0 (by simp)
  exact hy

theorem not_proves_K4_T :
    ¬ Proves K4Ax (.imp (.box (.atom "a")) (.atom "a")) := by
  intro hp
  have hf := singleton_irrefl_mem_ITF (0 : ℕ)
  have hTF : (({0} : Set ℕ), fun _ _ : ℕ => False) ∈ TF := ⟨⟨hf.1.1, hf.2.2⟩, hf.1.2⟩
  exact ((isReflOn_iff_holdsIn_TAx hf.1.1.2 "a").mpr (K4_APPR_VALID hp (by simp) _ hTF)).2 0
    (by simp)

theorem not_proves_K4_GL :
    ¬ Proves K4Ax (.imp (.box (.imp (.box (.atom "a")) (.atom "a"))) (.box (.atom "a"))) := by
  intro hp
  have hS5 := singleton_refl_mem_S5F (0 : ℕ)
  have hTRANS : (({0} : Set ℕ), fun x y : ℕ => x = 0 ∧ y = 0) ∈ TRANS :=
    ⟨hS5.1.1, hS5.1.2.1.isTransOn_of_isEuclOn hS5.1.2.2⟩
  have hno := ((trans_noInfiniteChain_iff_holdsIn_GLAx hS5.1.1.2 "a").mpr
    (K4_CHAR_VALID hp (by simp) _ hTRANS)).2
  exact hno ⟨fun _ => 0, fun _ => ⟨by simp, rfl, rfl⟩⟩

theorem not_proves_S4_B :
    ¬ Proves S4Ax (.imp (.atom "a") (.box (Form.diam (.atom "a")))) := by
  intro hp
  let W : Set Bool := Set.univ
  let R : Bool → Bool → Prop := fun x y => x = false ∨ y = true
  have hbin : IsBinaryRelOn R W := fun _ _ _ => ⟨trivial, trivial⟩
  have hrefl : IsReflOn R W := ⟨hbin, fun x _ => by cases x <;> simp [R]⟩
  have htrans : IsTransOn R W := ⟨hbin, fun x _ y _ z _ hxy hyz => by
    cases x <;> cases y <;> cases z <;> simp_all [R]⟩
  have hS4 : (W, R) ∈ S4Frame := ⟨⟨⟨false, trivial⟩, hbin⟩, hrefl, htrans⟩
  have hsymm := (isSymmOn_iff_holdsIn_BSchema hbin "a").mpr (S4_CHAR_VALID hp (by simp) _ hS4)
  rcases hsymm.2 false trivial true trivial (Or.inl rfl) with h | h <;> exact Bool.noConfusion h

theorem not_proves_T_GL :
    ¬ Proves TAx (.imp (.box (.imp (.box (.atom "a")) (.atom "a"))) (.box (.atom "a"))) := by
  intro hp
  have hS5 := singleton_refl_mem_S5F (0 : ℕ)
  have hREFL : (({0} : Set ℕ), fun x y : ℕ => x = 0 ∧ y = 0) ∈ REFL := ⟨hS5.1.1, hS5.1.2.1⟩
  have hno := ((trans_noInfiniteChain_iff_holdsIn_GLAx hS5.1.1.2 "a").mpr
    (T_CHAR_VALID hp (by simp) _ hREFL)).2
  exact hno ⟨fun _ => 0, fun _ => ⟨by simp, rfl, rfl⟩⟩

/-- Proper inclusions in Figures 1.1–1.2 (`ProperlyExtends`). -/
theorem K_lt_D : ProperlyExtends KAx DAx :=
  ⟨K_sub_D, .imp (.box (.atom "a")) (Form.diam (.atom "a")),
    .sysAxiom ⟨.atom "a", rfl⟩, not_proves_K_D⟩

theorem D_lt_T : ProperlyExtends DAx TAx :=
  ⟨D_sub_T, .imp (.box (.atom "a")) (.atom "a"),
    .sysAxiom ⟨.atom "a", rfl⟩, not_proves_D_T⟩

theorem K_lt_K4 : ProperlyExtends KAx K4Ax :=
  ⟨K_sub_K4, .imp (.box (.atom "a")) (.box (.box (.atom "a"))),
    .sysAxiom ⟨.atom "a", rfl⟩, not_proves_K_K4⟩

theorem K4_lt_S4 : ProperlyExtends K4Ax S4Ax :=
  ⟨K4_sub_S4, .imp (.box (.atom "a")) (.atom "a"),
    .sysAxiom (Or.inl ⟨.atom "a", rfl⟩), not_proves_K4_T⟩

theorem T_lt_S4 : ProperlyExtends TAx S4Ax :=
  ⟨T_sub_S4, .imp (.box (.atom "a")) (.box (.box (.atom "a"))),
    .sysAxiom (Or.inr ⟨.atom "a", rfl⟩), not_proves_T_K4⟩

theorem T_lt_B : ProperlyExtends TAx BAx :=
  ⟨T_sub_B, .imp (.atom "a") (.box (Form.diam (.atom "a"))),
    .sysAxiom (Or.inr ⟨.atom "a", rfl⟩), fun hp => not_proves_S4_B (T_sub_S4 _ hp)⟩

theorem B_lt_S5 : ProperlyExtends BAx S5Ax :=
  ⟨B_sub_S5, .imp (.box (.atom "a")) (.box (.box (.atom "a"))),
    K4_in_S5 (.atom "a"), not_proves_B_K4⟩

theorem S4_lt_S5 : ProperlyExtends S4Ax S5Ax :=
  ⟨S4_sub_S5, .imp (.atom "a") (.box (Form.diam (.atom "a"))),
    B_in_S5 (.atom "a"), not_proves_S4_B⟩

theorem K4_lt_GL : ProperlyExtends K4Ax GLAx :=
  ⟨K4_sub_GL, .imp (.box (.imp (.box (.atom "a")) (.atom "a"))) (.box (.atom "a")),
    .sysAxiom ⟨.atom "a", rfl⟩, not_proves_K4_GL⟩

/-- Refutation of the reversed display `S5 ⊆ B` in the compiled text of Lemma 1.4.3
(`chapters/Modal-Logic.tex`, lines 1026–1045): `S5` proves schema `4` (`K4_in_S5`), whereas `B`
does not (`not_proves_B_K4`). -/
theorem not_extends_S5_B : ¬ Extends S5Ax BAx := by
  intro h
  exact not_proves_B_K4 (h _ (K4_in_S5 (.atom "a")))

/-- Non-inclusions between `GL` and `T` / `D`. -/
theorem not_extends_GL_T : ¬ Extends GLAx TAx := fun h =>
  not_proves_T_GL (h _ (.sysAxiom ⟨.atom "a", rfl⟩))

theorem not_extends_T_GL : ¬ Extends TAx GLAx := fun h =>
  not_proves_GL_T (h _ (.sysAxiom ⟨.atom "a", rfl⟩))

theorem not_extends_D_GL : ¬ Extends DAx GLAx := fun h =>
  not_proves_GL_D (h _ (.sysAxiom ⟨.atom "a", rfl⟩))

/-! ### Extended Modal Cube Separations, Proper Extensions, and Non-Inclusions -/

theorem not_proves_K4B_D :
    ¬ Proves K4BAx (.imp (.box (.atom "a")) (Form.diam (.atom "a"))) := by
  intro hp
  have hf := singleton_irrefl_mem_ITF (0 : ℕ)
  have hK4B : (({0} : Set ℕ), fun _ _ : ℕ => False) ∈ K4BFrame :=
    ⟨hf.1.1, hf.2.2, ⟨hf.1.1.2, fun _ _ _ _ h => False.elim h⟩⟩
  obtain ⟨_, _, hy⟩ := ((isSerialOn_iff_holdsIn_DAx hf.1.1.2 "a").mpr
    (K4B_CHAR_VALID hp (by simp) _ hK4B)).2 0 (by simp)
  exact hy

theorem not_proves_K45_D :
    ¬ Proves K45Ax (.imp (.box (.atom "a")) (Form.diam (.atom "a"))) := by
  intro hp
  have hf := singleton_irrefl_mem_ITF (0 : ℕ)
  have hK45 : (({0} : Set ℕ), fun _ _ : ℕ => False) ∈ K45Frame :=
    ⟨hf.1.1, hf.2.2, ⟨hf.1.1.2, fun _ _ _ _ _ _ h _ => False.elim h⟩⟩
  obtain ⟨_, _, hy⟩ := ((isSerialOn_iff_holdsIn_DAx hf.1.1.2 "a").mpr
    (K45_CHAR_VALID hp (by simp) _ hK45)).2 0 (by simp)
  exact hy

private theorem bool_sink_mem_D45Frame :
    ((Set.univ : Set Bool), fun _ y : Bool => y = true) ∈ D45Frame := by
  have hbin : IsBinaryRelOn (fun _ y : Bool => y = true) Set.univ := fun _ _ _ => ⟨trivial, trivial⟩
  exact ⟨⟨⟨false, trivial⟩, hbin⟩, ⟨hbin, fun _ _ => ⟨true, trivial, rfl⟩⟩,
    ⟨hbin, fun _ _ _ _ _ _ _ hyz => hyz⟩, ⟨hbin, fun _ _ _ _ _ _ _ hxz => hxz⟩⟩

theorem not_proves_D45_T :
    ¬ Proves D45Ax (.imp (.box (.atom "a")) (.atom "a")) := by
  intro hp
  have h := (isReflOn_iff_holdsIn_TAx bool_sink_mem_D45Frame.1.2 "a").mpr
    (D45_CHAR_VALID hp (by simp) _ bool_sink_mem_D45Frame)
  exact Bool.noConfusion (h.2 false trivial)

theorem not_proves_D45_B :
    ¬ Proves D45Ax (.imp (.atom "a") (.box (Form.diam (.atom "a")))) := by
  intro hp
  have h := (isSymmOn_iff_holdsIn_BSchema bool_sink_mem_D45Frame.1.2 "a").mpr
    (D45_CHAR_VALID hp (by simp) _ bool_sink_mem_D45Frame)
  exact Bool.noConfusion (h.2 false trivial true trivial rfl)

private theorem fin3_path_mem_DBFrame :
    let R : Fin 3 → Fin 3 → Prop := fun x y =>
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    ((Set.univ : Set (Fin 3)), R) ∈ DBFrame := by
  dsimp only
  have hbin : IsBinaryRelOn (fun x y : Fin 3 =>
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) Set.univ :=
    fun _ _ _ => ⟨trivial, trivial⟩
  refine ⟨⟨⟨0, trivial⟩, hbin⟩, ⟨hbin, fun x _ => ?_⟩, ⟨hbin, fun x _ y _ hxy => ?_⟩⟩
  · match x with
    | 0 => exact ⟨1, trivial, Or.inl ⟨rfl, rfl⟩⟩
    | 1 => exact ⟨0, trivial, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | 2 => exact ⟨1, trivial, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem not_proves_DB_T :
    ¬ Proves DBAx (.imp (.box (.atom "a")) (.atom "a")) := by
  intro hp
  have h := (isReflOn_iff_holdsIn_TAx fin3_path_mem_DBFrame.1.2 "a").mpr
    (DB_CHAR_VALID hp (by simp) _ fin3_path_mem_DBFrame)
  exact absurd (h.2 0 trivial) (by decide)

theorem not_proves_DB_K4 :
    ¬ Proves DBAx (.imp (.box (.atom "a")) (.box (.box (.atom "a")))) := by
  intro hp
  have h := (isTransOn_iff_holdsIn_K4Ax fin3_path_mem_DBFrame.1.2 "a").mpr
    (DB_CHAR_VALID hp (by simp) _ fin3_path_mem_DBFrame)
  exact absurd (h.2 0 trivial 1 trivial 2 trivial (by decide) (by decide)) (by decide)

theorem not_proves_D5_K4 :
    ¬ Proves D5Ax (.imp (.box (.atom "a")) (.box (.box (.atom "a")))) := by
  intro hp
  let R : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x ≠ 0 ∧ y ≠ 0)
  have hbin : IsBinaryRelOn R Set.univ := fun _ _ _ => ⟨trivial, trivial⟩
  have hD5 : ((Set.univ : Set (Fin 3)), R) ∈ D5Frame := by
    refine ⟨⟨⟨0, trivial⟩, hbin⟩, ⟨hbin, fun x _ => ?_⟩, ⟨hbin, fun x _ y _ z _ hxy hxz => ?_⟩⟩
    · by_cases hx : x = 0
      · exact ⟨1, trivial, Or.inl ⟨hx, rfl⟩⟩
      · exact ⟨1, trivial, Or.inr ⟨hx, by decide⟩⟩
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨hx0, hy⟩ <;> rcases hxz with ⟨hx, rfl⟩ | ⟨hx, hz⟩
      · exact Or.inr ⟨by decide, by decide⟩
      · exact absurd rfl hx
      · exact absurd hx hx0
      · exact Or.inr ⟨hy, hz⟩
  have htr := (isTransOn_iff_holdsIn_K4Ax hbin "a").mpr (D5_CHAR_VALID hp (by simp) _ hD5)
  have h02 := htr.2 0 trivial 1 trivial 2 trivial (Or.inl ⟨rfl, rfl⟩)
    (Or.inr ⟨by decide, by decide⟩)
  rcases h02 with ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

theorem not_proves_S4_Five :
    ¬ Proves S4Ax (.imp (Form.diam (.atom "a")) (.box (Form.diam (.atom "a")))) := by
  intro hp
  let R : Bool → Bool → Prop := fun x y => x = false ∨ y = true
  have hbin : IsBinaryRelOn R Set.univ := fun _ _ _ => ⟨trivial, trivial⟩
  have hS4 : ((Set.univ : Set Bool), R) ∈ S4Frame :=
    ⟨⟨⟨false, trivial⟩, hbin⟩, ⟨hbin, fun x _ => by cases x <;> simp [R]⟩,
      ⟨hbin, fun x _ y _ z _ hxy hyz => by cases x <;> cases y <;> cases z <;> simp_all [R]⟩⟩
  have heucl := (isEuclOn_iff_holdsIn_FiveAx hbin "a").mpr (S4_CHAR_VALID hp (by simp) _ hS4)
  rcases heucl.2 false trivial true trivial false trivial (Or.inl rfl) (Or.inl rfl) with h | h <;>
    exact Bool.noConfusion h

theorem not_proves_S5_GL :
    ¬ Proves S5Ax (.imp (.box (.imp (.box (.atom "a")) (.atom "a"))) (.box (.atom "a"))) := by
  intro hp
  have hS5 := singleton_refl_mem_S5F (0 : ℕ)
  have hno := ((trans_noInfiniteChain_iff_holdsIn_GLAx hS5.1.1.2 "a").mpr
    (S5_CHAR_VALID hp (by simp) _ hS5.1)).2
  exact hno ⟨fun _ => 0, fun _ => ⟨by simp, rfl, rfl⟩⟩

/-- All remaining `ProperlyExtends` edges of the Modal Cube and Chapter 1 (`modal-Cube.PNG`). -/
theorem K_lt_T : ProperlyExtends KAx TAx :=
  ⟨K_sub_T, .imp (.box (.atom "a")) (.atom "a"), .sysAxiom ⟨.atom "a", rfl⟩,
    fun h => not_proves_D_T (K_sub_D _ h)⟩
theorem K_lt_B : ProperlyExtends KAx BAx :=
  ⟨K_sub_B, .imp (.atom "a") (.box (Form.diam (.atom "a"))), .sysAxiom (Or.inr ⟨.atom "a", rfl⟩),
    fun h => not_proves_S4_B (K_sub_S4 _ h)⟩
theorem K_lt_S4 : ProperlyExtends KAx S4Ax :=
  ⟨K_sub_S4, .imp (.box (.atom "a")) (.atom "a"), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    fun h => not_proves_D_T (K_sub_D _ h)⟩
theorem K_lt_S5 : ProperlyExtends KAx S5Ax :=
  ⟨K_sub_S5, .imp (.box (.atom "a")) (.atom "a"), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    fun h => not_proves_D_T (K_sub_D _ h)⟩
theorem K_lt_GL : ProperlyExtends KAx GLAx :=
  ⟨K_sub_GL, .imp (.box (.imp (.box (.atom "a")) (.atom "a"))) (.box (.atom "a")),
    .sysAxiom ⟨.atom "a", rfl⟩, fun h => not_proves_K4_GL (K_sub_K4 _ h)⟩
theorem D_lt_S4 : ProperlyExtends DAx S4Ax :=
  ⟨D_sub_S4, .imp (.box (.atom "a")) (.atom "a"), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    not_proves_D_T⟩
theorem D_lt_B : ProperlyExtends DAx BAx :=
  ⟨D_sub_B, .imp (.box (.atom "a")) (.atom "a"), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    not_proves_D_T⟩
theorem D_lt_S5 : ProperlyExtends DAx S5Ax :=
  ⟨D_sub_S5, .imp (.box (.atom "a")) (.atom "a"), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    not_proves_D_T⟩
theorem K_lt_KB : ProperlyExtends KAx KBAx :=
  ⟨K_sub_KB, .imp (.atom "a") (.box (Form.diam (.atom "a"))), .sysAxiom ⟨.atom "a", rfl⟩,
    fun h => not_proves_S4_B (K_sub_S4 _ h)⟩
theorem K_lt_K5 : ProperlyExtends KAx K5Ax :=
  ⟨K_sub_K5, .imp (Form.diam (.atom "a")) (.box (Form.diam (.atom "a"))),
    .sysAxiom ⟨.atom "a", rfl⟩, fun h => not_proves_S4_Five (K_sub_S4 _ h)⟩
theorem KB_lt_DB : ProperlyExtends KBAx DBAx :=
  ⟨KB_sub_DB, .imp (.box (.atom "a")) (Form.diam (.atom "a")), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    fun h => not_proves_K4B_D (KB_sub_K4B _ h)⟩
theorem DB_lt_B : ProperlyExtends DBAx BAx :=
  ⟨DB_sub_B, .imp (.box (.atom "a")) (.atom "a"), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    not_proves_DB_T⟩
theorem K4_lt_D4 : ProperlyExtends K4Ax D4Ax :=
  ⟨K4_sub_D4, .imp (.box (.atom "a")) (Form.diam (.atom "a")), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    fun h => not_proves_K45_D (K4_sub_K45 _ h)⟩
theorem D4_lt_S4 : ProperlyExtends D4Ax S4Ax :=
  ⟨D4_sub_S4, .imp (.box (.atom "a")) (.atom "a"), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    fun h => not_proves_D45_T (D4_sub_D45 _ h)⟩
theorem D_lt_D4 : ProperlyExtends DAx D4Ax :=
  ⟨D_sub_D4, .imp (.box (.atom "a")) (.box (.box (.atom "a"))),
    .sysAxiom (Or.inr ⟨.atom "a", rfl⟩), fun h => not_proves_DB_K4 (MODPROVES_MONO_AX
      (fun _ hD => Or.inl hD) h)⟩
theorem D_lt_D5 : ProperlyExtends DAx D5Ax :=
  ⟨D_sub_D5, .imp (Form.diam (.atom "a")) (.box (Form.diam (.atom "a"))),
    .sysAxiom (Or.inr ⟨.atom "a", rfl⟩), fun h => not_proves_S4_Five (D_sub_S4 _ h)⟩
theorem K5_lt_D5 : ProperlyExtends K5Ax D5Ax :=
  ⟨K5_sub_D5, .imp (.box (.atom "a")) (Form.diam (.atom "a")), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    fun h => not_proves_K45_D (K5_sub_K45 _ h)⟩
theorem K4_lt_K45 : ProperlyExtends K4Ax K45Ax :=
  ⟨K4_sub_K45, .imp (Form.diam (.atom "a")) (.box (Form.diam (.atom "a"))),
    .sysAxiom (Or.inr ⟨.atom "a", rfl⟩), fun h => not_proves_S4_Five (K4_sub_S4 _ h)⟩
theorem K5_lt_K45 : ProperlyExtends K5Ax K45Ax :=
  ⟨K5_sub_K45, .imp (.box (.atom "a")) (.box (.box (.atom "a"))),
    .sysAxiom (Or.inl ⟨.atom "a", rfl⟩), fun h => not_proves_D5_K4 (K5_sub_D5 _ h)⟩
theorem D4_lt_D45 : ProperlyExtends D4Ax D45Ax :=
  ⟨D4_sub_D45, .imp (Form.diam (.atom "a")) (.box (Form.diam (.atom "a"))),
    .sysAxiom (Or.inr (Or.inr ⟨.atom "a", rfl⟩)), fun h => not_proves_S4_Five (D4_sub_S4 _ h)⟩
theorem D5_lt_D45 : ProperlyExtends D5Ax D45Ax :=
  ⟨D5_sub_D45, .imp (.box (.atom "a")) (.box (.box (.atom "a"))),
    .sysAxiom (Or.inr (Or.inl ⟨.atom "a", rfl⟩)), not_proves_D5_K4⟩
theorem K45_lt_D45 : ProperlyExtends K45Ax D45Ax :=
  ⟨K45_sub_D45, .imp (.box (.atom "a")) (Form.diam (.atom "a")),
    .sysAxiom (Or.inl ⟨.atom "a", rfl⟩), not_proves_K45_D⟩
theorem KB_lt_K4B : ProperlyExtends KBAx K4BAx :=
  ⟨KB_sub_K4B, .imp (.box (.atom "a")) (.box (.box (.atom "a"))),
    .sysAxiom (Or.inl ⟨.atom "a", rfl⟩), fun h => not_proves_DB_K4 (KB_sub_DB _ h)⟩
theorem K4B_lt_S5 : ProperlyExtends K4BAx S5Ax :=
  ⟨K4B_sub_S5, .imp (.box (.atom "a")) (Form.diam (.atom "a")),
    T_sub_S5 _ (D_in_T (.atom "a")), not_proves_K4B_D⟩
theorem D45_lt_S5 : ProperlyExtends D45Ax S5Ax :=
  ⟨D45_sub_S5, .imp (.box (.atom "a")) (.atom "a"), .sysAxiom (Or.inl ⟨.atom "a", rfl⟩),
    not_proves_D45_T⟩

/-- Key non-inclusions across the Modal Cube and `GL` (`modal-Cube.PNG`, Figure 1.2). -/
theorem not_extends_B_S4 : ¬ Extends BAx S4Ax := fun h =>
  not_proves_S4_B (h _ (.sysAxiom (Or.inr ⟨.atom "a", rfl⟩)))
theorem not_extends_S4_B : ¬ Extends S4Ax BAx := fun h =>
  not_proves_B_K4 (h _ (.sysAxiom (Or.inr ⟨.atom "a", rfl⟩)))
theorem not_extends_D_K4 : ¬ Extends DAx K4Ax := fun h =>
  not_proves_K45_D (K4_sub_K45 _ (h _ (.sysAxiom ⟨.atom "a", rfl⟩)))
theorem not_extends_K4_D : ¬ Extends K4Ax DAx := fun h =>
  not_proves_DB_K4 (MODPROVES_MONO_AX (fun _ hD => Or.inl hD) (h _ (.sysAxiom ⟨.atom "a", rfl⟩)))
theorem not_extends_GL_S4 : ¬ Extends GLAx S4Ax := fun h =>
  not_proves_S5_GL (S4_sub_S5 _ (h _ (.sysAxiom ⟨.atom "a", rfl⟩)))
theorem not_extends_S4_GL : ¬ Extends S4Ax GLAx := fun h =>
  not_proves_GL_T (h _ (.sysAxiom (Or.inl ⟨.atom "a", rfl⟩)))
theorem not_extends_GL_S5 : ¬ Extends GLAx S5Ax := fun h =>
  not_proves_S5_GL (h _ (.sysAxiom ⟨.atom "a", rfl⟩))
theorem not_extends_S5_GL : ¬ Extends S5Ax GLAx := fun h =>
  not_proves_GL_T (h _ (.sysAxiom (Or.inl ⟨.atom "a", rfl⟩)))
theorem not_extends_K5_K4 : ¬ Extends K5Ax K4Ax := fun h =>
  not_proves_S4_Five (K4_sub_S4 _ (h _ (.sysAxiom ⟨.atom "a", rfl⟩)))
theorem not_extends_K4_K5 : ¬ Extends K4Ax K5Ax := fun h =>
  not_proves_D5_K4 (K5_sub_D5 _ (h _ (.sysAxiom ⟨.atom "a", rfl⟩)))
theorem not_extends_B_D45 : ¬ Extends BAx D45Ax := fun h =>
  not_proves_D45_T (h _ (.sysAxiom (Or.inl ⟨.atom "a", rfl⟩)))
theorem not_extends_D45_B : ¬ Extends D45Ax BAx := fun h =>
  not_proves_B_K4 (h _ (.sysAxiom (Or.inr (Or.inl ⟨.atom "a", rfl⟩))))

end Papers.arxiv_2506_10048

end
