import MRGridH2Square.Main

/-- Top-level export of the headline theorem for `mr-grid-h2-single-exponential`. -/
theorem mr_grid_h2_exponential_threshold :
    ∃ C : ℕ, 1 < C ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ (F : Type) (_ : Field F) (_ : Fintype F),
          Fintype.card F ≤ C ^ n ∧
          ∃ g : Fin 2 → Fin n × Fin n → F,
            MrGridH2.IsMRGridCode n 2 F g :=
  MrGridH2.mr_grid_h2_exponential_threshold
