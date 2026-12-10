theory RI_Atoms
  imports "Nominal2.Nominal2"
begin

text \<open>FV157, Appendix A: three disjoint sorts of atoms. This is an
  independent namespace, not an import of the Mindcom calculus.\<close>

atom_decl ri_name
atom_decl ri_vvar
atom_decl ri_handle

nominal_datatype ri_input =
    RILeaf ri_name
  | RIAdd ri_input ri_input
  | RIMul ri_input ri_input
  | RINeg ri_input

end
