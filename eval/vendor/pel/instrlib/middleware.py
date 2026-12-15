from threading import local

_thread_locals = local()

class RequestMiddleware:
    def __init__(self, get_response):
        self.get_response = get_response

    def __call__(self, request):
        _thread_locals.request = request
        _thread_locals.purposes_cache = {}
        response = self.get_response(request)
        del _thread_locals.request
        del _thread_locals.purposes_cache
        return response