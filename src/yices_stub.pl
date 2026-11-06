:- module(yices_stub, [
    yices_init/0,
    yices_exit/0,
    yices_context/1,
    yices_free_context/1,
    yices_parse_term/2,
    yices_assert_formula/3,
    yices_check/2,
    yices_declare_real/1,
    yices_declare_int/1,
    yices_declare_bool/1,
    yices_declare_function1/3,
    yices_term_to_string/5,
    yices_error_string/1,
    yices_get_model/3,
    yices_get_value_as_term/3,
    yices_formula_true_in_model/3
], [assertions]).

:- doc(title, "Stub of ciao_yices_2 for chclibs").

:- doc(module, "The predicates of @tt{ciao_yices(ciao_yices_2)} that
   chclibs uses, without a definition, for chclibs without ciao_yices
   (disabled or absent): a call raises an existence error.").

:- impl_defined([
    yices_init/0,
    yices_exit/0,
    yices_context/1,
    yices_free_context/1,
    yices_parse_term/2,
    yices_assert_formula/3,
    yices_check/2,
    yices_declare_real/1,
    yices_declare_int/1,
    yices_declare_bool/1,
    yices_declare_function1/3,
    yices_term_to_string/5,
    yices_error_string/1,
    yices_get_model/3,
    yices_get_value_as_term/3,
    yices_formula_true_in_model/3
]).
