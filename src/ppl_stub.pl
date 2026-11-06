:- module(ppl_stub, [
    ppl_Polyhedron_BHRZ03_widening_assign/2,
    ppl_Polyhedron_H79_widening_assign/2,
    ppl_Polyhedron_add_constraint/2,
    ppl_Polyhedron_add_constraints/2,
    ppl_Polyhedron_add_space_dimensions_and_embed/2,
    ppl_Polyhedron_bounded_BHRZ03_extrapolation_assign/3,
    ppl_Polyhedron_bounded_H79_extrapolation_assign/3,
    ppl_Polyhedron_contains_Polyhedron/2,
    ppl_Polyhedron_drop_some_non_integer_points/2,
    ppl_Polyhedron_equals_Polyhedron/2,
    ppl_Polyhedron_get_minimized_constraints/2,
    ppl_Polyhedron_intersection_assign/2,
    ppl_Polyhedron_is_disjoint_from_Polyhedron/2,
    ppl_Polyhedron_is_empty/1,
    ppl_Polyhedron_is_universe/1,
    ppl_Polyhedron_map_space_dimensions/2,
    ppl_Polyhedron_maximize/5,
    ppl_Polyhedron_minimize/5,
    ppl_Polyhedron_poly_hull_assign/2,
    ppl_Polyhedron_remove_space_dimensions/2,
    ppl_Polyhedron_space_dimension/2,
    ppl_all_affine_ranking_functions_PR_NNC_Polyhedron/2,
    ppl_finalize/0,
    ppl_initialize/0,
    ppl_new_NNC_Polyhedron_from_NNC_Polyhedron/2,
    ppl_new_NNC_Polyhedron_from_constraints/2,
    ppl_one_affine_ranking_function_MS_NNC_Polyhedron/2,
    ppl_one_affine_ranking_function_PR_NNC_Polyhedron/2,
    ppl_version/1
], [assertions]).

:- doc(title, "Stub of library(ppl) for chclibs").

:- doc(module, "The predicates of @lib{ppl} that chclibs uses, without a
   definition, for chclibs without ciao_ppl (disabled or absent): a
   call raises an existence error.").

:- impl_defined([
    ppl_Polyhedron_BHRZ03_widening_assign/2,
    ppl_Polyhedron_H79_widening_assign/2,
    ppl_Polyhedron_add_constraint/2,
    ppl_Polyhedron_add_constraints/2,
    ppl_Polyhedron_add_space_dimensions_and_embed/2,
    ppl_Polyhedron_bounded_BHRZ03_extrapolation_assign/3,
    ppl_Polyhedron_bounded_H79_extrapolation_assign/3,
    ppl_Polyhedron_contains_Polyhedron/2,
    ppl_Polyhedron_drop_some_non_integer_points/2,
    ppl_Polyhedron_equals_Polyhedron/2,
    ppl_Polyhedron_get_minimized_constraints/2,
    ppl_Polyhedron_intersection_assign/2,
    ppl_Polyhedron_is_disjoint_from_Polyhedron/2,
    ppl_Polyhedron_is_empty/1,
    ppl_Polyhedron_is_universe/1,
    ppl_Polyhedron_map_space_dimensions/2,
    ppl_Polyhedron_maximize/5,
    ppl_Polyhedron_minimize/5,
    ppl_Polyhedron_poly_hull_assign/2,
    ppl_Polyhedron_remove_space_dimensions/2,
    ppl_Polyhedron_space_dimension/2,
    ppl_all_affine_ranking_functions_PR_NNC_Polyhedron/2,
    ppl_finalize/0,
    ppl_initialize/0,
    ppl_new_NNC_Polyhedron_from_NNC_Polyhedron/2,
    ppl_new_NNC_Polyhedron_from_constraints/2,
    ppl_one_affine_ranking_function_MS_NNC_Polyhedron/2,
    ppl_one_affine_ranking_function_PR_NNC_Polyhedron/2,
    ppl_version/1
]).
